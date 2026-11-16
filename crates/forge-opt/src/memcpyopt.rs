//! Copy optimizations for moves of large values (Rust moves are `memcpy`s).
//!
//! * **Copy forwarding.** After `memcpy B, A, n`, and while neither range
//!   is overwritten, reads of `B` read `A` instead: a later `memcpy C, B, ..`
//!   becomes `memcpy C, A, ..` and `load B+k` becomes `load A+k`. A value
//!   moved through temporaries (`Box::new(expr)`: `t1 = e; t2 = t1; t3 =
//!   t2; *heap = t3`) is then copied once, and DSE removes the dead
//!   temporaries. Facts flow through straight-line code: a block with a
//!   single predecessor starts with its predecessor's facts.
//! * **Build in place.** A non-escaping slot that is only written by stores
//!   on the straight-line path leading to its single reader `memcpy D, S, n`
//!   is built directly in `D`: the stores sink to the copy, write `D`, and
//!   the copy disappears (e.g. `Box::new` builds the value before
//!   `__rust_alloc` returns its destination). Bytes of `S` that no
//!   store writes are uninitialized, so leaving `D`'s old bytes there is a
//!   refinement. With no store at all, the copy just goes.

use forge_ir::*;

use crate::PassCtx;
use crate::alias::{AliasInfo, Base, Loc, loc};
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    if !f.layout_insts().any(|(_, i)| matches!(f.inst(i), InstData::MemOp { kind: MemOpKind::Copy, .. })) {
        return false;
    }
    // Building in place first: forwarding would turn reads of the final
    // destination into reads of the temporary and keep it alive.
    let mut changed = build_in_place(f);
    changed |= forward(f, cx, !changed);
    changed
}

#[derive(Copy, Clone)]
struct Fact {
    /// Bytes `dst` hold the same contents as `src_loc`...
    dst: Loc,
    src_loc: Loc,
    /// ...which starts at this address value.
    src: Value,
}

const MAX_FACTS: usize = 16;

fn const_len(f: &Function, v: Value) -> Option<u64> {
    iconst_of(f, v).map(|(_, k)| k as u64).filter(|&n| n > 0 && n < (1 << 30))
}

/// `untouched`: the pass has not changed the function so far.
fn forward(f: &mut Function, cx: &PassCtx, untouched: bool) -> bool {
    let ana = crate::util::analyses_rpo(f);
    let cfg = &ana.cfg;
    let rpo = ana.rpo();
    let alias = AliasInfo::shared(f, rpo, cx, untouched);
    let mut end_facts: Vec<Option<Vec<Fact>>> = vec![None; f.blocks.len()];
    let mut changed = false;
    for &b in rpo {
        let preds = cfg.preds(b);
        let mut facts: Vec<Fact> = match preds {
            [p] if *p != b => end_facts[p.index()].clone().unwrap_or_default(),
            _ => Vec::new(),
        };
        let mut idx = 0;
        while idx < f.blocks[b.index()].insts.len() {
            let i = f.blocks[b.index()].insts[idx];
            match *f.inst(i) {
                InstData::Load { ty, flags, addr, offset } if !flags.contains(MemFlags::VOLATILE) => {
                    let l = loc(f, addr, offset as i64, ty.bytes() as u64);
                    if let Some(fa) = facts.iter().find(|fa| fa.dst.covers(&l)) {
                        let k = l.off - fa.dst.off;
                        if let Ok(k) = i32::try_from(k) {
                            let mut flags = flags.without(MemFlags::STACK).without(MemFlags::ALIGNED);
                            if !matches!(fa.src_loc.base, Base::Slot(_)) {
                                // Dereferenceable here, but not necessarily
                                // wherever a speculating pass may move it.
                                flags = flags.without(MemFlags::NOTRAP);
                            }
                            f.insts[i.index()] = InstData::Load { ty, flags, addr: fa.src, offset: k };
                            changed = true;
                        }
                    }
                }
                InstData::Store { flags, addr, offset, value } => {
                    let l = loc(f, addr, offset as i64, f.value_type(value).bytes() as u64);
                    let _ = flags;
                    facts.retain(|fa| !alias.may_alias(&l, &fa.dst) && !alias.may_alias(&l, &fa.src_loc));
                }
                InstData::MemOp { kind, args: [d, s, n] } => {
                    let len = const_len(f, n);
                    let dl = loc(f, d, 0, len.unwrap_or(u64::MAX));
                    if kind == MemOpKind::Copy
                        && let Some(len) = len
                    {
                        let sl = loc(f, s, 0, len);
                        if let Some(fa) = facts.iter().find(|fa| fa.dst.covers(&sl)).copied() {
                            let k = sl.off - fa.dst.off;
                            let nsl = Loc { base: fa.src_loc.base, off: fa.src_loc.off + k, size: len };
                            if !alias.may_alias(&dl, &nsl) || dl == nsl {
                                let ns = if k == 0 {
                                    fa.src
                                } else {
                                    let (ci, c) = make_const(f, Type::I64, k as u64 as u128).unwrap();
                                    let (ai, a) = make1(f, InstData::Binary { op: BinaryOp::Iadd, args: [fa.src, c] }, Type::I64);
                                    f.blocks[b.index()].insts.insert(idx, ai);
                                    f.blocks[b.index()].insts.insert(idx, ci);
                                    idx += 2;
                                    a
                                };
                                if dl == nsl {
                                    // Copying a range onto itself.
                                    f.blocks[b.index()].insts.remove(idx);
                                    changed = true;
                                    continue;
                                }
                                f.insts[i.index()] = InstData::MemOp { kind, args: [d, ns, n] };
                                changed = true;
                            }
                        }
                    }
                    // The destination changes.
                    facts.retain(|fa| !alias.may_alias(&dl, &fa.dst) && !alias.may_alias(&dl, &fa.src_loc));
                    if kind == MemOpKind::Copy
                        && let Some(len) = len
                        && let InstData::MemOp { args: [_, s, _], .. } = *f.inst(i)
                    {
                        let sl = loc(f, s, 0, len);
                        if !alias.may_alias(&dl, &sl) && dl.base != Base::Unknown && sl.base != Base::Unknown {
                            if facts.len() == MAX_FACTS {
                                facts.remove(0);
                            }
                            facts.push(Fact { dst: dl, src_loc: sl, src: s });
                        }
                    }
                }
                ref d if d.is_call() => {
                    if cx.attrs.is_some() {
                        facts.retain(|fa| !alias.call_may_write(f, cx, i, &fa.dst) && !alias.call_may_write(f, cx, i, &fa.src_loc));
                    } else {
                        facts.retain(|fa| !alias.call_may_touch(&fa.dst) && !alias.call_may_touch(&fa.src_loc));
                    }
                }
                ref d if d.writes_memory() => facts.clear(),
                _ => {}
            }
            idx += 1;
        }
        end_facts[b.index()] = Some(facts);
    }
    changed
}

/// See the module docs ("build in place").
fn build_in_place(f: &mut Function) -> bool {
    let (escaped, slots) = AliasInfo::slots(f);
    let ana = crate::util::analyses(f);
    let cfg = &ana.cfg;
    let ns = f.slots.len();
    // Per slot: the single copy out of it, and whether it is otherwise read.
    let mut copy_out: Vec<Option<(Block, Inst)>> = vec![None; ns];
    let mut bad = BitSet::new(ns);
    let slot_of = |f: &Function, v: Value| {
        let s = slots.get(f.resolve(v).index()).copied().unwrap_or(StackSlot::INVALID);
        (s.is_valid() && !escaped.contains(s.index())).then_some(s)
    };
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            match *f.inst(i) {
                InstData::Load { addr, .. } => {
                    if let Some(s) = slot_of(f, addr) {
                        bad.insert(s.index());
                    }
                }
                InstData::Store { addr, .. } => {
                    let _ = slot_of(f, addr);
                }
                InstData::MemOp { kind, args: [d, s, n] } => {
                    if let Some(sd) = slot_of(f, d) {
                        bad.insert(sd.index()); // written by a memop: not "stores only"
                    }
                    if let Some(ss) = slot_of(f, s) {
                        if kind != MemOpKind::Copy || const_len(f, n).is_none() || copy_out[ss.index()].is_some() {
                            bad.insert(ss.index());
                        } else {
                            copy_out[ss.index()] = Some((b, i));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut changed = false;
    for s in 0..ns {
        if bad.contains(s) {
            continue;
        }
        let Some((b, mc)) = copy_out[s] else { continue };
        let InstData::MemOp { args: [d, src, n], .. } = *f.inst(mc) else { continue };
        let len = const_len(f, n).unwrap();
        let sl = loc(f, src, 0, len);
        let dl = loc(f, d, 0, len);
        let mpos = f.block_insts(b).iter().position(|&x| x == mc).unwrap();
        // The straight-line chain of single predecessors ending at `b`:
        // every store into the slot must be on it (before the copy in `b`),
        // so all of them run, in this order, before every execution of the
        // copy. They then move to the copy and write `d` directly: the same
        // bytes at the same moment as the copy.
        let mut chain: Vec<Block> = vec![b];
        let mut cur = b;
        while let [p] = cfg.preds(cur) {
            if *p == b || chain.contains(p) || chain.len() > 64 {
                break;
            }
            chain.push(*p);
            cur = *p;
        }
        chain.reverse();
        let mut stores: Vec<(usize, usize, Inst)> = Vec::new();
        let mut ok = true;
        for &ob in &f.layout {
            for (k, &i) in f.block_insts(ob).iter().enumerate() {
                if let InstData::Store { addr, offset, value, .. } = *f.inst(i)
                    && slot_of(f, addr).is_some_and(|x| x.index() == s)
                {
                    let l = loc(f, addr, offset as i64, f.value_type(value).bytes() as u64);
                    match chain.iter().position(|&c| c == ob) {
                        Some(ci) if (ob != b || k < mpos) && sl.covers(&l) => stores.push((ci, k, i)),
                        _ => ok = false,
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        if stores.is_empty() {
            // Nothing writes the slot: the copy moves uninitialized bytes
            // (`[MaybeUninit::uninit(); N]` moved into the struct that holds
            // it: the 4 KB of stack scratch of every stable sort).
            f.blocks[b.index()].insts.retain(|&x| x != mc);
            changed = true;
            continue;
        }
        stores.sort_unstable_by_key(|&(ci, k, _)| (ci, k));
        let mut new: Vec<(Inst, InstData)> = Vec::new();
        for &(_, _, i) in &stores {
            let InstData::Store { flags, value, addr, offset } = *f.inst(i) else { unreachable!() };
            let l = loc(f, addr, offset as i64, 0);
            let Ok(rel) = i32::try_from(l.off - sl.off) else { break };
            let flags = flags.without(MemFlags::STACK).without(MemFlags::ALIGNED);
            new.push((i, InstData::Store { flags, value, addr: d, offset: rel }));
        }
        if new.len() != stores.len() {
            continue;
        }
        let _ = dl;
        for &(ci, _, i) in &stores {
            f.blocks[chain[ci].index()].insts.retain(|&x| x != i);
        }
        let order: Vec<Inst> = new.iter().map(|&(i, _)| i).collect();
        for (i, d) in new {
            f.insts[i.index()] = d;
        }
        let pos = f.block_insts(b).iter().position(|&x| x == mc).unwrap();
        f.blocks[b.index()].insts.splice(pos..pos + 1, order);
        changed = true;
    }
    changed
}
