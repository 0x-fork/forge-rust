//! Aggressive dead code elimination.
//!
//! Marks live everything reachable (through operands, and from block params
//! to the matching incoming branch arguments) from the roots: instructions
//! with side effects and the non-argument operands of terminators. Removes
//! every unmarked instruction and every unmarked block param (with its
//! branch arguments), which also deletes dead block-param cycles such as
//! unused loop-carried values. Linear time.
//!
//! A call of libc's `memcmp`, `bcmp` or `strlen` whose result nothing uses
//! is no root: they only read. (`slice.binary_search_by(|x| if key <
//! x.start { Greater } else if key > x.end { Less } else { Equal })` only
//! asks whether the answer is `Greater` inside its loop: for keys that
//! compare as bytes, the second `memcmp` is left with no reader.)

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    dce_with(f, Some(cx.decls))
}

pub fn dce(f: &mut Function) -> bool {
    dce_with(f, None)
}

/// A call that only reads memory and returns: removable when its result is
/// unused. Not the call an `invoke` belongs to (none of these unwinds, but
/// the terminator must keep its call).
fn reader_call(f: &Function, decls: Option<&ModuleDecls>, b: Block, i: Inst) -> bool {
    let (Some(decls), InstData::Call { callee, .. }) = (decls, f.inst(i)) else { return false };
    let d = decls.func(*callee);
    d.linkage == Linkage::Import
        && matches!(d.name.as_str(), "memcmp" | "bcmp" | "strlen")
        && !decls.may_unwind(*callee)
        && !matches!(f.block_insts(b), [.., c, t] if *c == i && matches!(f.inst(*t), InstData::Invoke { .. }))
}

fn dce_with(f: &mut Function, decls: Option<&ModuleDecls>) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    // For marking a live parameter, only the incoming argument lists matter.
    // Each head is a one-based index so that zero denotes an empty chain.
    let mut arg_heads = Vec::new();
    let mut arg_lists = Vec::new();
    let mut live_val = BitSet::new(f.values.len());
    let mut live_inst = BitSet::new(f.insts.len());
    let mut work: Vec<Value> = Vec::new();

    macro_rules! mark {
        ($v:expr) => {{
            let v = f.resolve($v);
            if live_val.insert(v.index()) {
                work.push(v);
            }
        }};
    }

    for &b in &f.layout {
        for &i in f.block_insts(b) {
            let d = f.inst(i);
            if d.is_terminator() {
                live_inst.insert(i.index());
                f.for_each_dest(i, |dest| {
                    if !dest.args.is_empty() {
                        if arg_heads.is_empty() {
                            arg_heads.resize(f.blocks.len(), 0);
                        }
                        let head = &mut arg_heads[dest.block.index()];
                        arg_lists.push((dest.args, *head));
                        *head = arg_lists.len();
                    }
                });
                match *d {
                    InstData::Brif { cond, .. } => mark!(cond),
                    InstData::Switch { arg, .. } => mark!(arg),
                    InstData::Return { args } => {
                        for &v in f.list(args) {
                            mark!(v);
                        }
                    }
                    _ => {}
                }
            } else if !d.is_removable_if_unused() && !reader_call(f, decls, b, i) {
                live_inst.insert(i.index());
                f.for_each_arg(i, |v| mark!(v));
            }
        }
    }
    while let Some(v) = work.pop() {
        match f.values[v.index()].def {
            ValueDef::Result(i, _) => {
                if live_inst.insert(i.index()) {
                    f.for_each_arg(i, |a| mark!(a));
                }
            }
            ValueDef::Param(b, idx) => {
                let mut cursor = arg_heads.get(b.index()).copied().unwrap_or(0);
                while cursor != 0 {
                    let (args, next) = arg_lists[cursor - 1];
                    if let Some(&a) = f.list(args).get(idx as usize) {
                        mark!(a);
                    }
                    cursor = next;
                }
            }
            ValueDef::Alias(_) => unreachable!(),
        }
    }

    drop((arg_heads, arg_lists));

    // Only a parameter deletion needs the terminators and edge indices.
    // The sweep changes arguments but keeps every terminator and destination.
    let mut incoming = None;
    let mut changed = false;
    let mut replaced = false;
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let n = f.blocks[b.index()].insts.len();
        f.blocks[b.index()].insts.retain(|i| live_inst.contains(i.index()));
        changed |= f.blocks[b.index()].insts.len() != n;
        // Overflow ops whose flag is dead become plain arithmetic.
        for k in 0..f.blocks[b.index()].insts.len() {
            let i = f.blocks[b.index()].insts[k];
            if let InstData::Overflow { op, args } = *f.inst(i) {
                if !live_val.contains(f.result(i, 1).index()) {
                    let bop = match op {
                        OverflowOp::Uadd | OverflowOp::Sadd => BinaryOp::Iadd,
                        OverflowOp::Usub | OverflowOp::Ssub => BinaryOp::Isub,
                        OverflowOp::Umul | OverflowOp::Smul => BinaryOp::Imul,
                    };
                    let r0 = f.result(i, 0);
                    let (ni, nv) = make1(f, InstData::Binary { op: bop, args }, f.value_type(r0));
                    f.replace_uses(r0, nv);
                    f.blocks[b.index()].insts[k] = ni;
                    changed = true;
                    replaced = true;
                }
            }
        }
        if b != entry {
            let params = &f.blocks[b.index()].params;
            if params.iter().any(|p| !live_val.contains(p.index())) {
                let keep: SmallVec<[bool; 8]> = params.iter().map(|p| live_val.contains(p.index())).collect();
                let edges = incoming.get_or_insert_with(|| incoming_edges(f));
                remove_block_params(f, b, &keep, &edges[b.index()]);
                changed = true;
            }
        }
    }
    if replaced {
        resolve_aliases(f);
    }
    changed
}
