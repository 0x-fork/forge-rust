//! Compare the first byte inline for lexicographic slice comparisons.
//! Tree searches over strings often decide the ordering on this byte.

use crate::{PassCtx, util::make1};
use forge_ir::*;

fn min_length(f: &Function, len: Value) -> bool {
    match f.value_inst_data(len) {
        Some(InstData::Binary { op: BinaryOp::Umin, .. }) => true,
        Some(&InstData::Select { cond, args }) => match f.value_inst_data(cond) {
            Some(InstData::Icmp {
                cc: IntCC::Ult | IntCC::Ule,
                args: cmp,
            }) => args == *cmp,
            Some(InstData::Icmp {
                cc: IntCC::Ugt | IntCC::Uge,
                args: [a, b],
            }) => args == [*b, *a],
            _ => false,
        },
        _ => false,
    }
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let mut sites = Vec::new();
    for (b, i) in f.layout_insts() {
        let InstData::Call { callee, args } = *f.inst(i) else { continue };
        let d = &cx.decls.funcs[callee.index()];
        if d.linkage != Linkage::Import || d.name != "memcmp" || f.blocks[b.index()].cold {
            continue;
        }
        let &[a, rhs, len] = f.list(args) else { continue };
        if f.num_results(i) == 1
            && f.value_type(f.first_result(i)) == Type::I32
            && [a, rhs, len].iter().all(|&v| f.value_type(v) == Type::PTR)
            && min_length(f, len)
            && !matches!(f.terminator(b).map(|t| f.inst(t)), Some(InstData::Invoke { .. }))
        {
            sites.push((b, i, [a, rhs, len]));
        }
    }
    if sites.is_empty() {
        return false;
    }
    let uses = crate::util::use_counts(f);
    // Split from the end so earlier sites stay in the original block.
    for &(b, i, args) in sites.iter().rev() {
        expand(f, b, i, args, &uses);
    }
    crate::util::resolve_aliases(f);
    true
}

fn emit(f: &mut Function, b: Block, data: InstData, ty: Type) -> Value {
    let (i, v) = make1(f, data, ty);
    f.append_inst(b, i);
    v
}

fn finish(f: &mut Function, b: Block, data: InstData) {
    let i = f.make_inst(data, &[]);
    f.append_inst(b, i);
}

#[derive(Clone, Copy)]
struct TieBreak {
    extend: Inst,
    select: Inst,
    equal: Value,
}

/// Rust slice ordering uses the length difference when the prefix matches.
/// On the unequal edge the byte difference already decides the result.
fn tie_break(f: &Function, after: &[Inst], cmp: Value, uses: &[u32]) -> Option<TieBreak> {
    let &[extend, select, ..] = after else { return None };
    if !matches!(*f.inst(extend), InstData::Unary { op: UnaryOp::Sext, ty: Type::I64, arg } if arg == cmp) {
        return None;
    }
    let wide = f.first_result(extend);
    let InstData::Select { cond, args: [nonzero, equal] } = *f.inst(select) else { return None };
    (cond == wide && nonzero == wide && uses[cmp.index()] == 1 && uses[wide.index()] == 2)
        .then_some(TieBreak { extend, select, equal })
}

fn expand(f: &mut Function, b: Block, call: Inst, [a, rhs, len]: [Value; 3], uses: &[u32]) {
    let pos = f.block_insts(b).iter().position(|&i| i == call).unwrap();
    let tie = tie_break(f, &f.block_insts(b)[pos + 1..], f.first_result(call), uses);
    let last = tie.map_or(call, |t| t.select);
    let old = f.first_result(last);
    let ty = f.value_type(old);
    let tail = f.blocks[b.index()].insts.split_off(pos + if tie.is_some() { 3 } else { 1 });
    f.blocks[b.index()].insts.truncate(pos);
    let [first, fallback, cont] = [(); 3].map(|_| f.create_block());
    let at = f.layout.iter().position(|&blk| blk == b).unwrap() + 1;
    f.layout.splice(at..at, [first, fallback, cont]);
    f.emit_order.clear();
    f.blocks[cont.index()].insts = tail;
    let result = f.append_block_param(cont, ty);
    let empty = tie.map_or_else(|| emit(f, b, InstData::Iconst { ty: Type::I32, imm: 0 }, Type::I32), |t| t.equal);
    let then_dest = f.block_call(first, &[]);
    let else_dest = f.block_call(cont, &[empty]);
    finish(f, b, InstData::Brif { cond: len, then_dest, else_dest });

    let [x, y] = [a, rhs].map(|addr| {
        let byte = emit(
            f,
            first,
            InstData::Load {
                ty: Type::I8,
                addr,
                offset: 0,
                flags: MemFlags::default(),
            },
            Type::I8,
        );
        emit(
            f,
            first,
            InstData::Unary {
                op: UnaryOp::Uext,
                ty,
                arg: byte,
            },
            ty,
        )
    });
    let diff = emit(
        f,
        first,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [x, y],
        },
        ty,
    );
    let then_dest = f.block_call(cont, &[diff]);
    let else_dest = f.block_call(fallback, &[]);
    finish(
        f,
        first,
        InstData::Brif {
            cond: diff,
            then_dest,
            else_dest,
        },
    );

    if let Some(t) = tie {
        f.append_inst(fallback, call);
        f.append_inst(fallback, t.extend);
    }
    let (slow_inst, slow_result) = make1(f, *f.inst(last), ty);
    f.append_inst(fallback, slow_inst);
    if let Some(&loc) = f.locs.get(last.index()) && loc != 0 {
        f.locs.resize(f.insts.len(), 0);
        f.locs[slow_inst.index()] = loc;
    }
    let dest = f.block_call(cont, &[slow_result]);
    finish(f, fallback, InstData::Jump { dest });
    f.replace_uses(old, result);
}
