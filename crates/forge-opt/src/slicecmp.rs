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
    // Split from the end so earlier sites stay in the original block.
    for &(b, i, args) in sites.iter().rev() {
        expand(f, b, i, args);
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

fn expand(f: &mut Function, b: Block, call: Inst, [a, rhs, len]: [Value; 3]) {
    let pos = f.block_insts(b).iter().position(|&i| i == call).unwrap();
    let tail = f.blocks[b.index()].insts.split_off(pos + 1);
    f.blocks[b.index()].insts.pop();
    let [first, fallback, cont] = [(); 3].map(|_| f.create_block());
    let at = f.layout.iter().position(|&blk| blk == b).unwrap() + 1;
    f.layout.splice(at..at, [first, fallback, cont]);
    f.emit_order.clear();
    f.blocks[cont.index()].insts = tail;
    let result = f.append_block_param(cont, Type::I32);
    let old = f.first_result(call);
    let zero = emit(f, b, InstData::Iconst { ty: Type::I32, imm: 0 }, Type::I32);
    let then_dest = f.block_call(first, &[]);
    let else_dest = f.block_call(cont, &[zero]);
    finish(
        f,
        b,
        InstData::Brif {
            cond: len,
            then_dest,
            else_dest,
        },
    );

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
                ty: Type::I32,
                arg: byte,
            },
            Type::I32,
        )
    });
    let diff = emit(
        f,
        first,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [x, y],
        },
        Type::I32,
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

    let (slow_call, slow_result) = make1(f, *f.inst(call), Type::I32);
    f.append_inst(fallback, slow_call);
    if let Some(&loc) = f.locs.get(call.index())
        && loc != 0
    {
        f.locs.resize(f.insts.len(), 0);
        f.locs[slow_call.index()] = loc;
    }
    let dest = f.block_call(cont, &[slow_result]);
    finish(f, fallback, InstData::Jump { dest });
    f.replace_uses(old, result);
}
