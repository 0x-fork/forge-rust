//! Loop idioms (`loop_idiom`): a loop that only fills bytes with a constant
//! becomes a `memset`.
//!
//! ```text
//! H(p):  c = icmp ult p, n ; brif c, B, E(..)        G(p0): c = icmp ult p0, n ; brif c, M, E(..)
//! B:     store.i8 k, base + p                   =>   M:     memset base + p0, k, n - p0 ; jump E(..)
//!        jump H(p + 1)
//! ```
//! (`vec![true; n]`'s fill loop.) `p` must be the only header param and
//! unused outside the loop, `n` and `base` loop-invariant, the exit edge's
//! arguments independent of the loop. A large fill runs at `memset` speed
//! (LLVM recognizes the same idiom); `ne` exit tests are accepted too.

use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    let mut changed = false;
    for (h, b) in crate::vectorize::two_block_loops(f) {
        changed |= try_memset(f, h, b);
    }
    if changed {
        remove_unreachable_blocks(f);
    }
    changed
}

fn try_memset(f: &mut Function, h: Block, b: Block) -> bool {
    let hp = f.block_params(h);
    if hp.len() != 1 {
        return false;
    }
    let p = hp[0];
    if f.value_type(p) != Type::I64 {
        return false;
    }
    let in_loop = |f: &Function, v: Value| match f.value_def(f.resolve(v)) {
        ValueDef::Param(pb, _) => pb == h || pb == b,
        ValueDef::Result(i, _) => f.block_insts(h).contains(&i) || f.block_insts(b).contains(&i),
        ValueDef::Alias(_) => true,
    };
    // Header: [consts] icmp; brif.
    let hi = f.block_insts(h);
    let (&ht, hbody) = hi.split_last().unwrap();
    let InstData::Brif { cond, then_dest, else_dest } = *f.inst(ht) else { return false };
    let (stay_true, exit) = if then_dest.block == b { (true, else_dest) } else { (false, then_dest) };
    if !hbody.iter().all(|&i| matches!(f.inst(i), InstData::Icmp { .. } | InstData::Iconst { .. })) {
        return false;
    }
    let Some(&InstData::Icmp { cc, args: [x, y] }) = f.value_inst_data(f.resolve(cond)) else { return false };
    let (x, y) = (f.resolve(x), f.resolve(y));
    // Stay while p < n.
    let n = match (cc, stay_true) {
        (IntCC::Ult, true) | (IntCC::Uge, false) | (IntCC::Ne, true) | (IntCC::Eq, false) if x == p => y,
        (IntCC::Ugt, true) | (IntCC::Ule, false) | (IntCC::Ne, true) | (IntCC::Eq, false) if y == p => x,
        _ => return false,
    };
    let ne_form = matches!(cc, IntCC::Ne | IntCC::Eq);
    if in_loop(f, n) || f.list(exit.args).iter().any(|&a| in_loop(f, a)) {
        return false;
    }
    // Body: addr = base + p; store k, addr; p' = p + 1; jump H(p').
    let bi = f.block_insts(b);
    if bi.len() != 4 {
        return false;
    }
    let InstData::Binary { op: BinaryOp::Iadd, args: [a0, a1] } = *f.inst(bi[0]) else { return false };
    let addr = f.first_result(bi[0]);
    let (a0, a1) = (f.resolve(a0), f.resolve(a1));
    let base = if a0 == p { a1 } else if a1 == p { a0 } else { return false };
    if in_loop(f, base) {
        return false;
    }
    let InstData::Store { flags, value, addr: sa, offset: 0 } = *f.inst(bi[1]) else { return false };
    if f.resolve(sa) != addr || flags.contains(MemFlags::VOLATILE) || f.value_type(value) != Type::I8 || iconst_of(f, value).is_none() {
        return false;
    }
    let InstData::Binary { op: BinaryOp::Iadd, args: [i0, i1] } = *f.inst(bi[2]) else { return false };
    let next = f.first_result(bi[2]);
    let (i0, i1) = (f.resolve(i0), f.resolve(i1));
    let one = if i0 == p { i1 } else if i1 == p { i0 } else { return false };
    if iconst_of(f, one).map(|x| x.1) != Some(1) {
        return false;
    }
    let InstData::Jump { dest } = *f.inst(bi[3]) else { return false };
    if dest.block != h || f.list(dest.args).len() != 1 || f.resolve(f.list(dest.args)[0]) != next {
        return false;
    }
    // p, the address and p + 1 are not used outside the loop.
    for &blk in &f.layout {
        if blk == h || blk == b {
            continue;
        }
        for &i in f.block_insts(blk) {
            let mut bad = false;
            f.for_each_arg(i, |v| {
                let v = f.resolve(v);
                bad |= v == p || v == addr || v == next;
            });
            if bad {
                return false;
            }
        }
    }
    // Build G(p0) and M; entry edges go to G.
    let g = f.create_block();
    let p0 = f.append_block_param(g, Type::I64);
    let m = f.create_block();
    let k = f.resolve(value);
    let (ci, cv) = make1(f, InstData::Icmp { cc: if ne_form { IntCC::Ne } else { IntCC::Ult }, args: [p0, n] }, Type::I8);
    f.append_inst(g, ci);
    let exit_args: Vec<Value> = f.list(exit.args).to_vec();
    let mc = f.block_call(m, &[]);
    let ec = f.block_call(exit.block, &exit_args);
    let br = f.make_inst(InstData::Brif { cond: cv, then_dest: mc, else_dest: ec }, &[]);
    f.append_inst(g, br);
    let (li, lv) = make1(f, InstData::Binary { op: BinaryOp::Isub, args: [n, p0] }, Type::I64);
    let (ai, av) = make1(f, InstData::Binary { op: BinaryOp::Iadd, args: [base, p0] }, Type::I64);
    let ms = f.make_inst(InstData::MemOp { kind: MemOpKind::Set, args: [av, k, lv] }, &[]);
    let ec2 = f.block_call(exit.block, &exit_args);
    let j = f.make_inst(InstData::Jump { dest: ec2 }, &[]);
    for i in [li, ai, ms, j] {
        f.append_inst(m, i);
    }
    let at = f.layout.iter().position(|&x| x == h).unwrap();
    f.layout.insert(at, m);
    f.layout.insert(at, g);
    // Retarget the entry edges (all preds of H except B).
    for blk in f.layout.clone() {
        if blk == b || blk == g || blk == m {
            continue;
        }
        let Some(t) = f.terminator(blk) else { continue };
        for e in 0..num_edges(f, t) {
            if edge(f, t, e).block == h {
                edge_mut(f, t, e).block = g;
            }
        }
    }
    true
}
