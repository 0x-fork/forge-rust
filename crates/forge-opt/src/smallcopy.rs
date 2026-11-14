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
//! Left alone: constant lengths (expanded by `instcombine` and the
//! backend), lengths that are a multiple of 16 or more (`len * 32`: arrays
//! of large elements are either empty or long), and cold blocks.

use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

/// Lengths up to this are copied inline.
const INLINE_MAX: u128 = 16;
/// Expansions per function (code size).
const MAX_SITES: usize = 24;

/// `n` is `x << k` or `x * c` with a factor of at least 16.
fn is_coarse(f: &Function, n: Value) -> bool {
    match f.value_inst_data(f.resolve(n)) {
        Some(&InstData::Binary { op: BinaryOp::Ishl, args: [_, k] }) => iconst_of(f, k).is_some_and(|(_, k)| k >= 2),
        Some(&InstData::Binary { op: BinaryOp::Imul, args: [a, b] }) => {
            [a, b].iter().any(|&x| iconst_of(f, x).is_some_and(|(_, c)| c != 0 && c % 4 == 0))
        }
        _ => false,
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
        let found = f.block_insts(b).iter().position(|&i| match *f.inst(i) {
            InstData::MemOp { kind: MemOpKind::Copy | MemOpKind::Move, args: [_, _, n] } => {
                !done.contains(&i) && iconst_of(f, n).is_none() && f.value_type(n) == Type::I64 && !is_coarse(f, n)
            }
            _ => false,
        });
        let Some(pos) = found else { continue };
        let m = f.block_insts(b)[pos];
        done.push(m);
        let InstData::MemOp { args: [dst, ..], .. } = *f.inst(m) else { unreachable!() };
        let tiny = !into_call_result(f, dst);
        expand(f, b, k, pos, tiny);
        sites += 1;
    }
    sites > 0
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
