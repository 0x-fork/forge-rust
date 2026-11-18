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

struct Access {
    /// Result of the load or value written by the store.
    value: Value,
    block: Block,
    pos: usize,
    offset: i64,
    size: i64,
}

#[derive(Default)]
struct Slot {
    bad: bool,
    stores: smallvec::SmallVec<[Access; 4]>,
    loads: smallvec::SmallVec<[Access; 4]>,
}

fn is_mem_read_call(decls: &ModuleDecls, callee: FuncId) -> bool {
    let d = decls.func(callee);
    d.linkage == Linkage::Import && matches!(d.name.as_str(), "memcmp" | "bcmp")
}

fn slot_accesses(f: &Function, decls: &ModuleDecls, rpo: &[Block]) -> Vec<Slot> {
    // Derived addresses: value -> (slot, offset if constant).
    let mut der = Derived { index: vec![u32::MAX; f.values.len()], data: Vec::new() };
    let mut slots: Vec<Slot> = (0..f.slots.len()).map(|_| Slot::default()).collect();
    for &b in rpo {
        for (k, &i) in f.block_insts(b).iter().enumerate() {
            let access = |value, offset, size| Access { value, block: b, pos: k, offset, size };
            match *f.inst(i) {
                InstData::StackAddr { slot, offset } => {
                    der.insert(f.first_result(i), (slot.0, Some(offset as i64)));
                }
                InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                    let (x, y) = (f.resolve(x), f.resolve(y));
                    let ((slot, base), other) = match (der.get(x), der.get(y)) {
                        (Some(base), None) => (base, y),
                        (None, Some(base)) => (base, x),
                        (Some((s, _)), Some((t, _))) => {
                            slots[s as usize].bad = true;
                            slots[t as usize].bad = true;
                            continue;
                        }
                        (None, None) => continue,
                    };
                    let offset = base.and_then(|o| iconst_of(f, other).map(|(_, c)| o + c as i64));
                    der.insert(f.first_result(i), (slot, offset));
                }
                InstData::Unary { op: UnaryOp::NonNull, arg, .. } => {
                    if let Some(dv) = der.get(f.resolve(arg)) {
                        der.insert(f.first_result(i), dv);
                    }
                }
                InstData::Load { addr, ty, flags, offset } if !flags.contains(MemFlags::VOLATILE) => {
                    if let Some((s, Some(base))) = der.get(f.resolve(addr)) {
                        let sl = &mut slots[s as usize];
                        if !sl.bad {
                            sl.loads.push(access(f.first_result(i), base + offset as i64, ty.bytes() as i64));
                        }
                    }
                }
                InstData::Store { value, addr, flags, offset } if !flags.contains(MemFlags::VOLATILE) => {
                    // Storing a slot address escapes it, including when it is stored into itself.
                    if let Some((s, _)) = der.get(f.resolve(value)) {
                        slots[s as usize].bad = true;
                    }
                    if let Some((s, base)) = der.get(f.resolve(addr)) {
                        let sl = &mut slots[s as usize];
                        if !sl.bad {
                            match base {
                                Some(base) => sl.stores.push(access(value, base + offset as i64, f.value_type(value).bytes() as i64)),
                                None => sl.bad = true,
                            }
                        }
                    }
                }
                InstData::Icmp { .. } => {}
                InstData::Call { callee, .. } if is_mem_read_call(decls, callee) => {}
                InstData::MemOp { kind: MemOpKind::Copy | MemOpKind::Move, args: [dst, _, _] } => {
                    if let Some((s, _)) = der.get(f.resolve(dst)) {
                        slots[s as usize].bad = true;
                    }
                }
                _ => f.for_each_arg(i, |v| {
                    if let Some((s, _)) = der.get(f.resolve(v)) {
                        slots[s as usize].bad = true;
                    }
                }),
            }
        }
    }
    slots
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    if f.slots.is_empty() {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let dt = ana.dt();
    let slots = slot_accesses(f, cx.decls, &dt.rpo);
    let mut changed = false;
    for sl in &slots {
        if sl.bad {
            continue;
        }
        for load in &sl.loads {
            let mut writers = sl.stores.iter().filter(|s| s.offset < load.offset + load.size && load.offset < s.offset + s.size);
            let ty = f.value_type(load.value);
            let replacement = match writers.next() {
                Some(store) => {
                    if store.offset > load.offset || load.offset + load.size > store.offset + store.size || writers.next().is_some() {
                        continue;
                    }
                    let Some((_, bits)) = const_of(f, store.value) else { continue };
                    let dominates = if store.block == load.block { store.pos < load.pos } else { dt.dominates(store.block, load.block) };
                    if !dominates {
                        continue;
                    }
                    let shift = (load.offset - store.offset) * 8;
                    let v = (bits >> shift) & (u128::MAX >> (128 - load.size * 8));
                    const_data(ty, v)
                }
                // Unwritten bytes, including padding, can be replaced with zero.
                None if ty == Type::V128 => Some(vconst_data(0)),
                None => const_data(ty, 0),
            };
            let Some(data) = replacement else { continue };
            let (ci, cv) = make1(f, data, ty);
            f.blocks[load.block.index()].insts[load.pos] = ci;
            f.replace_uses(load.value, cv);
            changed = true;
        }
    }
    if changed {
        f.resolve_all_aliases();
    }
    changed
}

/// Derived addresses, `value -> (slot, offset if constant)`, as a dense
/// index for operand lookups with offsets stored only for derived values.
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
        self.index[v.index()] = self.data.len() as u32;
        self.data.push(d);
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
            f.for_each_arg(i, |arg| {
                let v = f.resolve(arg);
                let s = der[v.index()];
                if s == u32::MAX {
                    return;
                }
                let ok = match d {
                    InstData::Load { flags, .. } if !flags.contains(MemFlags::VOLATILE) => {
                        loads.push((i, s));
                        true
                    }
                    InstData::MemOp { kind: MemOpKind::Copy, args } => {
                        let [dst, src, len] = args.map(|a| f.resolve(a));
                        if dst == v {
                            // A qualifying copy has three distinct operands: a stack
                            // address, a data symbol and an integer constant.
                            let whole = matches!(f.value_inst_data(v), Some(InstData::StackAddr { offset: 0, .. }))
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
            });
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_unique_dominating_store_can_supply_written_bytes() {
        let mut module = forge_ir::parse::parse_module(r#"
func @f() -> i64 export {
  ss0 = slot 16 align 8
block0:
  v0 = stack_addr ss0
  v1 = iconst.i64 7
  store v1, v0
  jump block1
block1:
  v2 = load.i8 v0
  v3 = load.i8 v0+4
  v4 = load.i8 v0+8
  v5 = iconst.i8 9
  store v5, v0+4
  store v5, v0+8
  v6 = iadd v2, v3
  v7 = iadd v6, v4
  v8 = uext.i64 v7
  return v8
}
"#).unwrap();
        let f = module.bodies[0].as_mut().unwrap();
        let cx = PassCtx { decls: &module.decls, level: crate::OptLevel::O2, attrs: None };
        assert!(run(f, &cx));
        forge_ir::verify::verify_function(f, Some(&module.decls)).unwrap();
        let remaining: Vec<_> = f.layout_insts().filter_map(|(_, i)| match f.inst(i) {
            InstData::Load { offset, .. } => Some(*offset),
            _ => None,
        }).collect();
        // Offset 4 has two writers. At offset 8 the store follows the load.
        assert_eq!(remaining, [4, 8]);
        assert!(!run(f, &cx));
    }

    #[test]
    fn storing_a_slot_address_into_itself_escapes_the_slot() {
        let mut module = forge_ir::parse::parse_module(r#"
func @f() -> i64 export {
  ss0 = slot 16 align 8
block0:
  v0 = stack_addr ss0
  v1 = iconst.i64 42
  store v1, v0
  store v0, v0+8
  v2 = load.i64 v0
  return v2
}
"#).unwrap();
        let f = module.bodies[0].as_mut().unwrap();
        let cx = PassCtx { decls: &module.decls, level: crate::OptLevel::O2, attrs: None };
        forge_ir::verify::verify_function(f, Some(&module.decls)).unwrap();
        assert!(!run(f, &cx));
    }
}
