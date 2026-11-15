//! Loads of stack-slot bytes that a single store writes.
//!
//! ```text
//! store 1, ss+56            (the only write of byte 56)
//! loop:
//!   n = load.i8 ss+56   =>  n = 1
//!   call memcmp(p, ss+48, len)
//! ```
//! `str::split(';')` keeps its `CharSearcher` on the stack because the
//! needle's address goes to `memcmp`; the needle length, written once when
//! the searcher is built, is reloaded on every match. When every use of a
//! slot's address only reads (loads, `memcmp`/`bcmp`, a memcpy source) or
//! writes at a constant offset, a load whose bytes come from exactly one
//! store of a constant, and that the store dominates, is that constant.
//! (With the length known, `memcmp` is expanded and the slot is promoted.)

use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

#[derive(Default, Clone)]
struct Slot {
    bad: bool,
    /// (store, offset, size); nothing is recorded once the slot is bad.
    stores: smallvec::SmallVec<[(Inst, i64, i64); 4]>,
    /// (load, offset, size)
    loads: smallvec::SmallVec<[(Inst, i64, i64); 4]>,
}

fn is_mem_read_call(decls: &ModuleDecls, callee: FuncId) -> bool {
    let d = decls.func(callee);
    d.linkage == Linkage::Import && matches!(d.name.as_str(), "memcmp" | "bcmp")
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    if f.slots.is_empty() {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let (_cfg, dt) = (&ana.cfg, ana.dt());
    // Derived addresses: value -> (slot, offset if constant).
    let mut der = Derived { index: vec![u32::MAX; f.values.len()], data: Vec::new() };
    let mut slots = vec![Slot::default(); f.slots.len()];
    // Block and position of every instruction (dense: looked up by index).
    let mut pos: Vec<(Block, usize)> = vec![(Block::INVALID, 0); f.insts.len()];
    for &b in &dt.rpo {
        for (k, &i) in f.block_insts(b).iter().enumerate() {
            pos[i.index()] = (b, k);
            let d = *f.inst(i);
            match d {
                InstData::StackAddr { slot, offset } => {
                    der.insert(f.first_result(i), (slot.0, Some(offset as i64)));
                    continue;
                }
                InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                    let (x, y) = (f.resolve(x), f.resolve(y));
                    match (der.get(x), der.get(y)) {
                        (Some((s, o)), None) | (None, Some((s, o))) => {
                            let other = if der.get(x).is_some() { y } else { x };
                            let off = match (o, iconst_of(f, other)) {
                                (Some(o), Some((_, c))) => Some(o + c as i64),
                                _ => None,
                            };
                            der.insert(f.first_result(i), (s, off));
                        }
                        (Some((s, _)), Some((t, _))) => {
                            slots[s as usize].bad = true;
                            slots[t as usize].bad = true;
                        }
                        _ => {}
                    }
                    continue;
                }
                InstData::Unary { op: UnaryOp::NonNull, arg, .. } => {
                    if let Some(dv) = der.get(f.resolve(arg)) {
                        der.insert(f.first_result(i), dv);
                    }
                    continue;
                }
                _ => {}
            }
            let mut uses: smallvec::SmallVec<[Value; 4]> = smallvec::SmallVec::new();
            f.for_each_arg(i, |v| uses.push(f.resolve(v)));
            for v in uses {
                let Some((s, o)) = der.get(v) else { continue };
                let sl = &mut slots[s as usize];
                if sl.bad {
                    continue;
                }
                match d {
                    InstData::Load { ty, flags, offset, .. } if !flags.contains(MemFlags::VOLATILE) => {
                        if let Some(o) = o {
                            sl.loads.push((i, o + offset as i64, ty.bytes() as i64));
                        }
                    }
                    InstData::Store { flags, value, offset, .. } if !flags.contains(MemFlags::VOLATILE) && f.resolve(value) != v => {
                        match o {
                            Some(o) => sl.stores.push((i, o + offset as i64, f.value_type(value).bytes() as i64)),
                            None => sl.bad = true,
                        }
                    }
                    InstData::Icmp { .. } => {}
                    InstData::Call { callee, .. } if is_mem_read_call(cx.decls, callee) => {}
                    InstData::MemOp { kind: MemOpKind::Copy | MemOpKind::Move, args } if f.resolve(args[0]) != v => {}
                    _ => sl.bad = true,
                }
            }
        }
    }
    let mut changed = false;
    for sl in &slots {
        if sl.bad || (sl.stores.is_empty() && sl.loads.is_empty()) {
            continue;
        }
        for &(l, lo, ls) in &sl.loads {
            // Bytes that nothing ever writes are uninitialized: any value
            // will do (the padding of a value copied word by word).
            if !sl.stores.iter().any(|&(_, so, ss)| so < lo + ls && lo < so + ss) {
                let ty = f.value_type(f.first_result(l));
                let (lb, lk) = pos[l.index()];
                if !lb.is_valid() {
                    continue;
                }
                let (ci, cv) = if ty == Type::V128 { make_vconst(f, 0) } else if let Some(c) = make_const(f, ty, 0) { c } else { continue };
                let old = f.first_result(l);
                f.blocks[lb.index()].insts[lk] = ci;
                f.replace_uses(old, cv);
                changed = true;
                continue;
            }
            let mut writer = None;
            let mut n = 0;
            for &(s, so, ss) in &sl.stores {
                if so < lo + ls && lo < so + ss {
                    n += 1;
                    writer = Some((s, so, ss));
                }
            }
            let (1, Some((s, so, ss))) = (n, writer) else { continue };
            if so > lo || lo + ls > so + ss {
                continue;
            }
            let InstData::Store { value, .. } = *f.inst(s) else { continue };
            let Some((_, bits)) = const_of(f, value) else { continue };
            let ((sb, sk), (lb, lk)) = (pos[s.index()], pos[l.index()]);
            if !sb.is_valid() || !lb.is_valid() {
                continue;
            }
            if !(if sb == lb { sk < lk } else { dt.dominates(sb, lb) }) {
                continue;
            }
            let ty = f.value_type(f.first_result(l));
            let shift = (lo - so) * 8;
            let v = (bits >> shift) & (u128::MAX >> (128 - ls * 8));
            let Some((ci, cv)) = make_const(f, ty, v) else { continue };
            let old = f.first_result(l);
            let insts = &mut f.blocks[lb.index()].insts;
            insts[lk] = ci;
            f.replace_uses(old, cv);
            changed = true;
        }
    }
    if changed {
        f.resolve_all_aliases();
    }
    changed
}

/// Derived addresses, `value -> (slot, offset if constant)`, as a dense
/// index into the few entries there are (every operand is looked up).
struct Derived {
    index: Vec<u32>,
    data: Vec<(u32, Option<i64>)>,
}

impl Derived {
    #[inline]
    fn get(&self, v: Value) -> Option<(u32, Option<i64>)> {
        let k = self.index[v.index()];
        (k != u32::MAX).then(|| self.data[k as usize])
    }

    fn insert(&mut self, v: Value, d: (u32, Option<i64>)) {
        let k = self.index[v.index()];
        if k == u32::MAX {
            self.index[v.index()] = self.data.len() as u32;
            self.data.push(d);
        } else {
            self.data[k as usize] = d;
        }
    }
}

/// What is known of a slot in [`const_copies`].
#[derive(Copy, Clone)]
enum Filled {
    /// Never written so far.
    No,
    /// Written only by copies of the read-only bytes at `data + offset`.
    By(DataId, i32),
    Bad,
}

/// A slot that only holds a copy of constant data is that data:
///
/// ```text
/// memcpy ss, @table, 256        (the only write of ss)
/// b = load.i8 ss+i         =>   b = load.i8 @table+i
/// ```
/// Indexing a `const` array (`const WORD: [bool; 256]`, then `WORD[b]`) is
/// compiled as a move of the constant into a temporary and a load from
/// it: 256 bytes copied for one of them, wherever `is_word_byte` is
/// inlined. When the only uses of the slot's address are loads, copies
/// *from* it, and copies of the whole slot from the same defined read-only
/// data, its `stack_addr`s become the address of the data and the copies
/// go (threading leaves one per path). (A
/// read that the copy does not dominate reads uninitialized bytes: any
/// value will do, and the data is as readable as the slot was.)
pub fn const_copies(f: &mut Function, cx: &PassCtx) -> bool {
    if f.slots.is_empty() || !f.layout_insts().any(|(_, i)| matches!(f.inst(i), InstData::MemOp { kind: MemOpKind::Copy, .. })) {
        return false;
    }
    let ana = crate::util::analyses_rpo(f);
    let rpo = ana.rpo();
    // Derived addresses: value -> slot.
    let mut der: Vec<u32> = vec![u32::MAX; f.values.len()];
    let mut state = vec![Filled::No; f.slots.len()];
    let mut addrs: Vec<(Inst, u32)> = Vec::new();
    let mut loads: Vec<(Inst, u32)> = Vec::new();
    let mut copies: Vec<(Inst, Block, u32)> = Vec::new();
    for &b in rpo {
        for &i in f.block_insts(b) {
            let d = *f.inst(i);
            match d {
                InstData::StackAddr { slot, .. } => {
                    der[f.first_result(i).index()] = slot.0;
                    addrs.push((i, slot.0));
                    continue;
                }
                InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                    let (s, t) = (der[f.resolve(x).index()], der[f.resolve(y).index()]);
                    match (s != u32::MAX, t != u32::MAX) {
                        (true, false) => der[f.first_result(i).index()] = s,
                        (false, true) => der[f.first_result(i).index()] = t,
                        (true, true) => {
                            state[s as usize] = Filled::Bad;
                            state[t as usize] = Filled::Bad;
                        }
                        _ => {}
                    }
                    continue;
                }
                InstData::Unary { op: UnaryOp::NonNull, arg, .. } => {
                    let s = der[f.resolve(arg).index()];
                    if s != u32::MAX {
                        der[f.first_result(i).index()] = s;
                    }
                    continue;
                }
                _ => {}
            }
            let mut uses: smallvec::SmallVec<[Value; 4]> = smallvec::SmallVec::new();
            f.for_each_arg(i, |v| uses.push(f.resolve(v)));
            for (n, &v) in uses.iter().enumerate() {
                let s = der[v.index()];
                if s == u32::MAX {
                    continue;
                }
                let ok = match d {
                    InstData::Load { flags, .. } if !flags.contains(MemFlags::VOLATILE) => {
                        loads.push((i, s));
                        true
                    }
                    InstData::MemOp { kind: MemOpKind::Copy, args } => {
                        let [dst, src, len] = args.map(|a| f.resolve(a));
                        if dst == v {
                            // The whole slot, from defined read-only data.
                            let whole = n == 0
                                && matches!(f.value_inst_data(v), Some(InstData::StackAddr { offset: 0, .. }))
                                && iconst_of(f, len).is_some_and(|(_, k)| k == f.slots[s as usize].size as u128);
                            let from = match f.value_inst_data(src) {
                                Some(&InstData::SymbolAddr { sym: Symbol::Data(g), offset }) if offset >= 0 => cx.decls.datas.get(g.index()).and_then(|dd| {
                                    let fits = offset as u64 + f.slots[s as usize].size as u64 <= dd.bytes.len() as u64;
                                    (dd.kind == DataKind::ReadOnly && !matches!(dd.linkage, Linkage::Import | Linkage::Weak) && fits).then_some((g, offset))
                                }),
                                _ => None,
                            };
                            match (whole, from, state[s as usize]) {
                                (true, Some(from), Filled::No) => {
                                    state[s as usize] = Filled::By(from.0, from.1);
                                    copies.push((i, b, s));
                                    true
                                }
                                (true, Some(from), Filled::By(g, offset)) if from == (g, offset) => {
                                    copies.push((i, b, s));
                                    true
                                }
                                _ => false,
                            }
                        } else {
                            src == v && len != v
                        }
                    }
                    _ => false,
                };
                if !ok {
                    state[s as usize] = Filled::Bad;
                }
            }
        }
    }
    for &(i, s) in &addrs {
        if let (Filled::By(_, at), &InstData::StackAddr { offset, .. }) = (state[s as usize], f.inst(i)) {
            if at.checked_add(offset).is_none() {
                state[s as usize] = Filled::Bad;
            }
        }
    }
    let mut changed = false;
    for (i, s) in addrs {
        let Filled::By(g, at) = state[s as usize] else { continue };
        let InstData::StackAddr { offset, .. } = *f.inst(i) else { continue };
        f.insts[i.index()] = InstData::SymbolAddr { sym: Symbol::Data(g), offset: at + offset };
        changed = true;
    }
    if !changed {
        return false;
    }
    for (i, s) in loads {
        let Filled::By(g, _) = state[s as usize] else { continue };
        if let InstData::Load { flags, .. } = &mut f.insts[i.index()] {
            flags.0 &= !MemFlags::STACK.0;
            if cx.decls.datas[g.index()].align < f.slots[s as usize].align {
                flags.0 &= !MemFlags::ALIGNED.0;
            }
        }
    }
    for (i, b, s) in copies {
        if matches!(state[s as usize], Filled::By(..)) {
            f.blocks[b.index()].insts.retain(|&x| x != i);
        }
    }
    true
}
