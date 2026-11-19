//! Copies of unknown length: short ones are done inline.
//!
//! ```text
//! memcpy dst, src, n      =>   n > 16 ? memcpy dst, src, n
//!                            : n >= 8 ? two (overlapping) 8-byte moves
//!                            : n >= 4 ? two 4-byte moves
//!                            : n >= 1 ? bytes 0, n/2 and n-1
//!                            : nothing
//! ```
//! Strings of a parser are a few bytes long (identifiers, punctuation,
//! short literals): `String::push_str`, `Box<str>::clone` and `to_string`
//! pay a call through a stub, libc's size dispatch and the return for each
//! of them. Every branch loads everything before it stores, so the
//! expansion is also right for `memmove`.
//!
//! A copy into what a call just returned (the new buffer of `String::from`
//! or `to_vec`) leaves lengths 1 to 3 to the call: right after the
//! allocator returns, that branch chain costs more than it saves
//! (serde_json deserializing short strings: 6% of the time spent there).
//!
//! A shift within an array (inserting or removing a key in a B-tree node)
//! often moves only a few records. For records of 16 to 32 bytes in
//! whole 8-byte words, dispatch on the element count and copy those cases
//! inline. Other scaled lengths and cold blocks keep the library call.

use forge_ir::*;

use crate::PassCtx;
use crate::alias::{Base, decompose};
use crate::util::*;

/// Lengths up to this are copied inline.
const INLINE_MAX: u128 = 16;
/// Expansions per function (code size).
const MAX_SITES: usize = 24;

/// The byte count is scaled in multiples of at least four.
fn is_coarse(f: &Function, n: Value) -> bool {
    match f.value_inst_data(f.resolve(n)) {
        Some(&InstData::Binary { op: BinaryOp::Ishl, args: [_, k] }) => iconst_of(f, k).is_some_and(|(_, k)| k >= 2),
        Some(&InstData::Binary { op: BinaryOp::Imul, args: [a, b] }) => {
            [a, b].iter().any(|&x| iconst_of(f, x).is_some_and(|(_, c)| c != 0 && c % 4 == 0))
        }
        _ => false,
    }
}

/// Number and size of the elements in a move of medium-sized records.
fn element_count(f: &Function, n: Value) -> Option<(Value, i32)> {
    let &InstData::Binary { op, args: [x, y] } = f.value_inst_data(n)? else { return None };
    let (count, bytes) = match op {
        BinaryOp::Ishl => (x, match f.iconst_value(y)? { 4 => 16, 5 => 32, _ => return None }),
        BinaryOp::Imul => match (iconst_of(f, x), iconst_of(f, y)) {
            (None, Some((_, bytes))) => (x, bytes),
            (Some((_, bytes)), None) => (y, bytes),
            _ => return None,
        },
        _ => return None,
    };
    matches!(bytes, 16 | 24 | 32).then_some((count, bytes as i32))
}

/// A shift starts and ends one array element apart. Recover that byte
/// displacement from the two indices so the inline stores use the same
/// base register as the loads.
struct ArrayShift {
    count: Value,
    displacement: i32,
}

fn array_shift(f: &Function, dst: Value, src: Value, len: Value) -> Option<ArrayShift> {
    let (count, stride) = element_count(f, len)?;
    let element = |addr| {
        let &InstData::Binary { op: BinaryOp::Iadd, args: [a, b] } = f.value_inst_data(addr)? else { return None };
        [(a, b), (b, a)].into_iter().find_map(|(base, scaled)| {
            let (index, scale) = element_count(f, scaled)?;
            let (root, offset) = decompose(f, index, 0);
            (scale == stride && root != Base::Unknown).then_some((base, root, offset))
        })
    };
    let (base, index, from) = element(src)?;
    let (other, next, to) = element(dst)?;
    let step = to.wrapping_sub(from);
    if base == other && index == next && matches!(step, -1 | 1) {
        Some(ArrayShift { count, displacement: step as i32 * stride })
    } else {
        None
    }
}

/// `dst` is what a call returned (a new allocation: `String::from`,
/// `to_vec`), possibly through `nonnull` and block params fed by one.
fn into_call_result(f: &Function, dst: Value) -> bool {
    let mut v = f.resolve(dst);
    for _ in 0..4 {
        match f.value_inst_data(v) {
            Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) => v = f.resolve(arg),
            Some(InstData::Call { .. }) => return true,
            Some(_) => return false,
            None => {
                // A block param: some edge passes a call's result.
                let ValueDef::Param(pb, k) = f.value_def(v) else { return false };
                let mut found = false;
                for &b in &f.layout {
                    let Some(t) = f.terminator(b) else { continue };
                    for e in 0..num_edges(f, t) {
                        let bc = edge(f, t, e);
                        if bc.block == pb
                            && let Some(&a) = f.list(bc.args).get(k as usize)
                        {
                            let mut a = f.resolve(a);
                            if let Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = f.value_inst_data(a) {
                                a = f.resolve(arg);
                            }
                            found |= matches!(f.value_inst_data(a), Some(InstData::Call { .. }));
                        }
                    }
                }
                return found;
            }
        }
    }
    false
}

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    let mut sites = 0;
    let mut k = 0;
    // Copies already expanded (they now sit in their `call` block).
    let mut done: Vec<Inst> = Vec::new();
    // Blocks appended while expanding (the continuation holds the rest of
    // the split block) are visited in turn.
    while k < f.layout.len() && sites < MAX_SITES {
        let b = f.layout[k];
        k += 1;
        if f.blocks[b.index()].cold {
            continue;
        }
        let found = f.block_insts(b).iter().enumerate().find_map(|(pos, &i)| {
            let InstData::MemOp { kind: kind @ (MemOpKind::Copy | MemOpKind::Move), args: [dst, src, len] } = *f.inst(i) else {
                return None;
            };
            if done.contains(&i) || iconst_of(f, len).is_some() || f.value_type(len) != Type::I64 {
                return None;
            }
            if !is_coarse(f, len) {
                return Some((pos, i, None));
            }
            if kind != MemOpKind::Move {
                return None;
            }
            Some((pos, i, Some(array_shift(f, dst, src, len)?)))
        });
        let Some((pos, m, shift)) = found else { continue };
        done.push(m);
        if let Some(shift) = shift {
            expand_shift(f, b, k, pos, shift);
        } else {
            let InstData::MemOp { args: [dst, ..], .. } = *f.inst(m) else { unreachable!() };
            let tiny = !into_call_result(f, dst);
            expand(f, b, k, pos, tiny);
        }
        sites += 1;
    }
    sites > 0
}

fn expand_shift(f: &mut Function, b: Block, at: usize, pos: usize, shift: ArrayShift) {
    let tail = f.blocks[b.index()].insts.split_off(pos + 1);
    let move_inst = f.blocks[b.index()].insts.pop().unwrap();
    let InstData::MemOp { args: [_, src, len], .. } = *f.inst(move_inst) else { unreachable!() };
    let [one, two, three, four, fallback, cont] = [(); 6].map(|_| f.create_block());
    f.layout.splice(at..at, [fallback, four, three, two, one, cont]);
    f.emit_order.clear();
    f.blocks[cont.index()].insts = tail;
    let jump = |f: &mut Function, b, target| {
        let dest = f.block_call(target, &[]);
        let i = f.make_inst(InstData::Jump { dest }, &[]);
        f.append_inst(b, i);
    };
    // Derive the other end of the shift from its source. Only the
    // library path needs addresses and sizes as separate values.
    let delta = shift.displacement;
    let (ki, off) = make_const(f, Type::I64, delta as u64 as u128).unwrap();
    f.append_inst(fallback, ki);
    let (ai, dest) = make1(f, InstData::Binary { op: BinaryOp::Iadd, args: [src, off] }, Type::I64);
    f.append_inst(fallback, ai);
    let (li, new_len) = make1(f, *f.value_inst_data(len).unwrap(), Type::I64);
    f.append_inst(fallback, li);
    f.insts[move_inst.index()] = InstData::MemOp { kind: MemOpKind::Move, args: [dest, src, new_len] };
    f.append_inst(fallback, move_inst);
    jump(f, fallback, cont);
    let origin = if delta > 0 {
        src
    } else {
        let (i, end) = make1(f, InstData::Binary { op: BinaryOp::Iadd, args: [src, len] }, Type::I64);
        f.append_inst(b, i);
        end
    };
    let mut cases = Vec::new();
    let mut next = cont;
    for (n, fast) in [(1, one), (2, two), (3, three), (4, four)] {
        cases.push((n, f.block_call(fast, &[])));
        // Right shifts start at the last record, left shifts at the first.
        // Fall through one shared copy per remaining record.
        let start = if delta > 0 { (n as i32 - 1) * delta } else { n as i32 * delta };
        let end = start + delta.abs();
        let mut loads = smallvec::SmallVec::<[(Value, i32); 2]>::new();
        for offset in (start..end).step_by(16) {
            let ty = if end - offset < 16 { Type::I64 } else { Type::V128 };
            let (i, value) = make1(f, InstData::Load { ty, flags: MemFlags::default(), addr: origin, offset }, ty);
            f.append_inst(fast, i);
            loads.push((value, offset));
        }
        for (value, offset) in loads {
            let i = f.make_inst(InstData::Store { flags: MemFlags::default(), value, addr: origin, offset: offset + delta }, &[]);
            f.append_inst(fast, i);
        }
        jump(f, fast, next);
        next = fast;
    }
    let default = f.block_call(fallback, &[]);
    let table = f.create_switch(SwitchData { cases, default });
    let sw = f.make_inst(InstData::Switch { arg: shift.count, table }, &[]);
    f.append_inst(b, sw);
}

/// Expands the copy at `pos` of `b`; the new blocks go to `layout[at..]`.
/// Without `tiny`, lengths 1 to 3 go to the call.
fn expand(f: &mut Function, b: Block, at: usize, pos: usize, tiny: bool) {
    let m = f.block_insts(b)[pos];
    let InstData::MemOp { args: [dst, src, n], .. } = *f.inst(m) else { unreachable!() };
    let (dst, src, n) = (f.resolve(dst), f.resolve(src), f.resolve(n));
    let tail = f.blocks[b.index()].insts.split_off(pos + 1);
    f.blocks[b.index()].insts.pop();
    let [call, small, b8, lt8, b4, lt4, b1, cont] = [(); 8].map(|_| f.create_block());
    f.blocks[cont.index()].insts = tail;
    f.layout.splice(at..at, [small, b8, lt8, b4, lt4, b1, call, cont]);
    f.emit_order.clear();

    let ins = |f: &mut Function, blk: Block, d: InstData, ty: Type| -> Value {
        let (i, v) = make1(f, d, ty);
        f.append_inst(blk, i);
        v
    };
    let konst = |f: &mut Function, blk: Block, k: i64| ins(f, blk, InstData::Iconst { ty: Type::I64, imm: k }, Type::I64);
    let term = |f: &mut Function, blk: Block, d: InstData| {
        let i = f.make_inst(d, &[]);
        f.append_inst(blk, i);
    };
    let jump = |f: &mut Function, blk: Block, to: Block| {
        let dest = f.block_call(to, &[]);
        term(f, blk, InstData::Jump { dest });
    };
    let brif = |f: &mut Function, blk: Block, cond: Value, t: Block, e: Block| {
        let then_dest = f.block_call(t, &[]);
        let else_dest = f.block_call(e, &[]);
        term(f, blk, InstData::Brif { cond, then_dest, else_dest });
    };
    let fl = MemFlags::default();
    let load = |f: &mut Function, blk: Block, ty: Type, addr: Value, offset: i32| ins(f, blk, InstData::Load { ty, flags: fl, addr, offset }, ty);
    let store = |f: &mut Function, blk: Block, value: Value, addr: Value, offset: i32| term(f, blk, InstData::Store { flags: fl, value, addr, offset });
    let add = |f: &mut Function, blk: Block, a: Value, b: Value| ins(f, blk, InstData::Binary { op: BinaryOp::Iadd, args: [a, b] }, Type::I64);

    // b: long copies call.
    let k16 = konst(f, b, INLINE_MAX as i64);
    let c = ins(f, b, InstData::Icmp { cc: IntCC::Ugt, args: [n, k16] }, Type::I8);
    brif(f, b, c, call, small);
    f.append_inst(call, m);
    jump(f, call, cont);
    // 8..=16 and 4..=7: the first and the last word.
    for (blk, next, ty, w) in [(small, lt8, Type::I64, 8i64), (lt8, lt4, Type::I32, 4)] {
        let body = if w == 8 { b8 } else { b4 };
        let kw = konst(f, blk, w);
        let c = ins(f, blk, InstData::Icmp { cc: IntCC::Uge, args: [n, kw] }, Type::I8);
        brif(f, blk, c, body, next);
        let x = load(f, body, ty, src, 0);
        let se = add(f, body, src, n);
        let y = load(f, body, ty, se, -(w as i32));
        store(f, body, x, dst, 0);
        let de = add(f, body, dst, n);
        store(f, body, y, de, -(w as i32));
        jump(f, body, cont);
    }
    // 1..=3: the first, the middle and the last byte.
    if !tiny {
        brif(f, lt4, n, call, cont);
        jump(f, b1, cont);
        return;
    }
    brif(f, lt4, n, b1, cont);
    let k1 = konst(f, b1, 1);
    let h = ins(f, b1, InstData::Binary { op: BinaryOp::Ushr, args: [n, k1] }, Type::I64);
    let x = load(f, b1, Type::I8, src, 0);
    let sh = add(f, b1, src, h);
    let y = load(f, b1, Type::I8, sh, 0);
    let se = add(f, b1, src, n);
    let z = load(f, b1, Type::I8, se, -1);
    store(f, b1, x, dst, 0);
    let dh = add(f, b1, dst, h);
    store(f, b1, y, dh, 0);
    let de = add(f, b1, dst, n);
    store(f, b1, z, de, -1);
    jump(f, b1, cont);
}
