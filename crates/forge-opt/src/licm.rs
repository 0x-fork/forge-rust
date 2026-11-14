//! Loop-invariant code motion.
//!
//! Gives every natural loop a preheader (a block outside the loop whose
//! only successor is the header; created when missing), then hoists, from
//! the innermost loops outwards, every instruction whose operands are all
//! defined outside the loop and which can execute speculatively:
//! * pure instructions (constants themselves stay put: they are copied into
//!   the preheader when a hoisted instruction needs them);
//! * division/remainder by a constant that is neither 0 nor -1;
//! * non-volatile loads marked both `readonly` and `notrap`;
//! * other non-volatile loads when nothing in the loop may write their
//!   bytes (no aliasing store or copy, no call that may touch them) and
//!   reading them in the preheader cannot fault: they are already read
//!   before the loop with no call in between (e.g. a partition's pivot,
//!   with the scratch buffer it writes being a different `noalias` slice),
//!   or they read an argument's dereferenceable bytes
//!   ([`Function::deref_args`]: `self.table`'s pointer in a loop over
//!   `&mut self` that only writes the table's elements).

use forge_ir::analysis::{Cfg, DomTree, LoopInfo};
use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    licm(f, cx)
}

fn hoistable(f: &Function, d: &InstData) -> bool {
    match *d {
        InstData::Iconst { .. } | InstData::Fconst { .. } => false,
        InstData::Binary { op, args: [_, b] } if op.can_trap() => match iconst_of(f, b) {
            Some((ty, k)) => k != 0 && (!matches!(op, BinaryOp::Sdiv | BinaryOp::Srem) || sext(ty, k) != -1),
            None => false,
        },
        InstData::Load { flags, .. } => {
            flags.contains(MemFlags::READONLY) && flags.contains(MemFlags::NOTRAP) && !flags.contains(MemFlags::VOLATILE)
        }
        _ => d.is_pure(),
    }
}

/// Ensures every loop has a preheader. Returns true if blocks were created.
fn make_preheaders(f: &mut Function, cfg: &Cfg, li: &LoopInfo) -> bool {
    let mut created = false;
    let mut in_loop = BitSet::new(f.blocks.len());
    let mut new_before: FxHashMap<Block, Block> = FxHashMap::default();
    for l in &li.loops {
        in_loop.clear();
        for &b in &l.blocks {
            in_loop.insert(b.index());
        }
        let h = l.header;
        let outside: SmallVec<[Block; 4]> = cfg.preds(h).iter().copied().filter(|p| !in_loop.contains(p.index())).collect();
        if outside.len() == 1 {
            let p = outside[0];
            if let Some(t) = f.terminator(p) {
                if matches!(f.inst(t), InstData::Jump { .. }) {
                    continue;
                }
            }
        }
        if outside.is_empty() {
            continue;
        }
        // Create a preheader with the header's param types.
        let ph = f.create_block();
        let tys: SmallVec<[Type; 4]> = f.block_params(h).iter().map(|&p| f.value_type(p)).collect();
        let params: SmallVec<[Value; 4]> = tys.iter().map(|&t| f.append_block_param(ph, t)).collect();
        for &p in &outside {
            let t = f.terminator(p).unwrap();
            for e in 0..num_edges(f, t) {
                if edge(f, t, e).block == h {
                    edge_mut(f, t, e).block = ph;
                }
            }
        }
        let dest = f.block_call(h, &params);
        let j = f.make_inst(InstData::Jump { dest }, &[]);
        f.append_inst(ph, j);
        new_before.insert(h, ph);
        created = true;
    }
    if created {
        let mut layout = Vec::with_capacity(f.layout.len() + new_before.len());
        for &b in &f.layout {
            if let Some(&ph) = new_before.get(&b) {
                layout.push(ph);
            }
            layout.push(b);
        }
        f.layout = layout;
    }
    created
}

pub fn licm(f: &mut Function, cx: &PassCtx) -> bool {
    if !may_have_loops(f) {
        return false;
    }
    let removed = remove_unreachable_blocks(f);
    let mut cfg = Cfg::compute(f);
    let mut dt = DomTree::compute(f, &cfg);
    let mut li = LoopInfo::compute(f, &cfg, &dt);
    if li.loops.is_empty() {
        return removed;
    }
    let mut changed = removed;
    if make_preheaders(f, &cfg, &li) {
        changed = true;
        cfg = Cfg::compute(f);
        dt = DomTree::compute(f, &cfg);
        li = LoopInfo::compute(f, &cfg, &dt);
    }
    let mut iblock = inst_blocks(f);
    // Entry params with their dereferenceable bytes.
    let deref: SmallVec<[(Value, i64); 4]> = match f.entry_block() {
        Some(e) => {
            let params = f.block_params(e);
            f.deref_args.iter().chain(&f.ro_args).filter_map(|&(i, n)| params.get(i as usize).map(|&p| (p, n as i64))).collect()
        }
        None => SmallVec::new(),
    };
    let alias = crate::alias::AliasInfo::compute_cx(f, cx);
    let mut in_loop = BitSet::new(f.blocks.len());
    // Innermost loops first (headers of inner loops come later in RPO).
    for l in li.loops.iter().rev() {
        in_loop.clear();
        for &b in &l.blocks {
            in_loop.insert(b.index());
        }
        let h = l.header;
        let outside: SmallVec<[Block; 2]> = cfg.preds(h).iter().copied().filter(|p| !in_loop.contains(p.index())).collect();
        if outside.len() != 1 {
            continue;
        }
        let ph = outside[0];
        let invariant = |f: &Function, iblock: &[Block], v: Value| -> bool {
            match f.value_def(v) {
                ValueDef::Param(b, _) => !in_loop.contains(b.index()),
                ValueDef::Result(i, _) => {
                    let b = iblock.get(i.index()).copied().unwrap_or(Block::INVALID);
                    !b.is_valid() || !in_loop.contains(b.index())
                }
                ValueDef::Alias(_) => unreachable!(),
            }
        };
        // Memory the loop may write (for hoisting plain loads).
        let mut writes: SmallVec<[crate::alias::Loc; 8]> = SmallVec::new();
        let mut opaque = false;
        for &b in &l.blocks {
            for &i in f.block_insts(b) {
                match *f.inst(i) {
                    InstData::Store { addr, offset, value, .. } => writes.push(crate::alias::loc(f, addr, offset as i64, f.value_type(value).bytes() as u64)),
                    InstData::MemOp { args: [d, _, n], .. } => {
                        let len = iconst_of(f, n).map_or(u64::MAX, |(_, k)| k as u64);
                        writes.push(crate::alias::loc(f, d, 0, len));
                    }
                    ref d if (d.is_call() && crate::fnattr::inst_clobbers(cx, d)) || (!d.is_call() && d.writes_memory() && !matches!(d, InstData::Store { .. } | InstData::MemOp { .. })) => opaque = true,
                    _ => {}
                }
            }
        }
        let alias = &alias;
        let plain_load_ok = |f: &Function, i: Inst| -> bool {
            let InstData::Load { ty, flags, addr, offset } = *f.inst(i) else { return false };
            if flags.contains(MemFlags::VOLATILE) || opaque || writes.len() > 64 {
                return false;
            }
            let l = crate::alias::loc(f, addr, offset as i64, ty.bytes() as u64);
            if writes.iter().any(|w| alias.may_alias(w, &l)) {
                return false;
            }
            let in_arg = || {
                let (base, off) = crate::alias::decompose(f, addr, offset as i64);
                let crate::alias::Base::Val(v) = base else { return false };
                !ty.is_vector() && deref.iter().any(|&(p, n)| p == v && off >= 0 && off + ty.bytes() as i64 <= n)
            };
            in_arg() || crate::ifconv::loaded_before_in(f, &cfg, &dt, i, ph)
        };
        let mut hoisted: Vec<Inst> = Vec::new();
        let mut const_copies: FxHashMap<Value, Value> = FxHashMap::default();
        let mut hoisted_set = BitSet::new(f.insts.len());
        let blocks: Vec<Block> = dt.rpo.iter().copied().filter(|b| in_loop.contains(b.index())).collect();
        for &b in &blocks {
            let n = f.blocks[b.index()].insts.len();
            for k in 0..n.saturating_sub(1) {
                let i = f.blocks[b.index()].insts[k];
                let d = *f.inst(i);
                if !hoistable(f, &d) && !(matches!(d, InstData::Load { .. }) && plain_load_ok(f, i)) {
                    continue;
                }
                let mut ok = true;
                let mut consts: SmallVec<[Value; 2]> = SmallVec::new();
                f.for_each_arg(i, |v| {
                    if invariant(f, &iblock, v) {
                        return;
                    }
                    if const_of(f, v).is_some() {
                        consts.push(v);
                    } else {
                        ok = false;
                    }
                });
                if !ok {
                    continue;
                }
                // Copy in-loop constants into the preheader.
                for c in consts {
                    if const_copies.contains_key(&c) {
                        continue;
                    }
                    let cd = *f.value_inst_data(c).unwrap();
                    let ty = f.value_type(c);
                    let (ci, cv) = make1(f, cd, ty);
                    if iblock.len() <= ci.index() {
                        iblock.resize(ci.index() + 1, Block::INVALID);
                    }
                    iblock[ci.index()] = ph;
                    hoisted.push(ci);
                    const_copies.insert(c, cv);
                }
                if !const_copies.is_empty() {
                    f.map_args(i, |v| const_copies.get(&v).copied().unwrap_or(v));
                }
                iblock[i.index()] = ph;
                hoisted_set.insert(i.index());
                hoisted.push(i);
            }
        }
        if hoisted.is_empty() {
            continue;
        }
        changed = true;
        for &b in &blocks {
            f.blocks[b.index()].insts.retain(|i| !hoisted_set.contains(i.index()));
        }
        let insts = &mut f.blocks[ph.index()].insts;
        let term = insts.pop().unwrap();
        insts.extend(hoisted);
        insts.push(term);
    }
    changed
}
