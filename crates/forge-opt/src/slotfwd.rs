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

use forge_ir::analysis::{Cfg, DomTree};
use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

#[derive(Default, Clone)]
struct Slot {
    bad: bool,
    /// (store, offset, size)
    stores: Vec<(Inst, i64, i64)>,
    /// (load, offset, size)
    loads: Vec<(Inst, i64, i64)>,
}

fn is_mem_read_call(decls: &ModuleDecls, callee: FuncId) -> bool {
    let d = decls.func(callee);
    d.linkage == Linkage::Import && matches!(d.name.as_str(), "memcmp" | "bcmp")
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    if f.slots.is_empty() {
        return false;
    }
    let cfg = Cfg::compute(f);
    let dt = DomTree::compute(f, &cfg);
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
