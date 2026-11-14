//! Removal of loops whose work is never used.
//!
//! ```text
//! h(p): x = load p            (no stores, calls, traps)
//!       brif (x == 5), b, exit(a)
//! b:    q = iadd p, 32
//!       jump h(q)             =>   entry edges jump to exit(a)
//! ```
//! A loop qualifies when it has no side effects (only pure instructions and
//! non-volatile loads), none of its values is used outside it, and all its
//! exit edges go to one block with the same arguments (defined outside the
//! loop). Rust has no forward-progress guarantee, so the loop must also
//! provably terminate: its header reads memory at a pointer that every back
//! edge advances by a nonzero constant. An endless run would read ever
//! further away from any allocation, which is undefined behavior, so every
//! defined execution leaves the loop, through the one exit, with the same
//! arguments. (This is syn's `Cursor` walk over `None` groups whose result
//! `peek_keyword` drops; LLVM keeps it: it cannot assume progress for Rust.)

use forge_ir::analysis::{Cfg, DomTree, LoopInfo};
use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    if !may_have_loops(f) {
        return false;
    }
    let mut changed = false;
    for _ in 0..8 {
        if !remove_one(f) {
            break;
        }
        changed = true;
        remove_unreachable_blocks(f);
    }
    changed
}

fn strip(f: &Function, v: Value) -> Value {
    let mut v = f.resolve(v);
    while let Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = f.value_inst_data(v) {
        v = f.resolve(arg);
    }
    v
}

fn remove_one(f: &mut Function) -> bool {
    let cfg = Cfg::compute(f);
    let dt = DomTree::compute(f, &cfg);
    let li = LoopInfo::compute(f, &cfg, &dt);
    'loops: for l in li.loops.iter().rev() {
        let h = l.header;
        let mut in_loop = BitSet::new(f.blocks.len());
        for &b in &l.blocks {
            in_loop.insert(b.index());
        }
        // Defined in the loop.
        let mut def = BitSet::new(f.values.len());
        for &b in &l.blocks {
            for &p in f.block_params(b) {
                def.insert(p.index());
            }
            for &i in f.block_insts(b) {
                for r in f.inst_results(i) {
                    def.insert(r.index());
                }
            }
        }
        // Side effects and exits.
        let mut exit: Option<(Block, SmallVec<[Value; 4]>)> = None;
        for &b in &l.blocks {
            for &i in f.block_insts(b) {
                let d = f.inst(i);
                let ok = match d {
                    InstData::Load { flags, .. } => !flags.contains(MemFlags::VOLATILE),
                    InstData::Trap { .. } => false,
                    InstData::Binary { op: BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem, args: [_, y] } => {
                        iconst_of(f, *y).is_some_and(|(_, c)| c != 0)
                    }
                    d if d.is_terminator() => true,
                    d => !d.writes_memory() && !d.is_call() && !d.reads_memory(),
                };
                if !ok {
                    continue 'loops;
                }
            }
            let Some(t) = f.terminator(b) else { continue 'loops };
            for e in 0..num_edges(f, t) {
                let bc = edge(f, t, e);
                if in_loop.contains(bc.block.index()) {
                    continue;
                }
                let args: SmallVec<[Value; 4]> = f.list(bc.args).iter().map(|&v| f.resolve(v)).collect();
                if args.iter().any(|a| def.contains(a.index())) {
                    continue 'loops;
                }
                match &exit {
                    None => exit = Some((bc.block, args)),
                    Some((eb, ea)) if *eb == bc.block && *ea == args => {}
                    _ => continue 'loops,
                }
            }
        }
        let Some((eb, eargs)) = exit else { continue };
        // No other use outside the loop.
        for &b in &f.layout {
            if in_loop.contains(b.index()) {
                continue;
            }
            let mut used = false;
            for &i in f.block_insts(b) {
                f.for_each_arg(i, |v| used |= def.contains(f.resolve(v).index()));
            }
            if used {
                continue 'loops;
            }
        }
        // Termination: a header param advanced by a nonzero constant on every
        // back edge and used as a load address in the header.
        let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(h));
        let progress = params.iter().enumerate().any(|(pi, &p)| {
            let mut back = false;
            for &b in &l.blocks {
                let Some(t) = f.terminator(b) else { return false };
                for e in 0..num_edges(f, t) {
                    let bc = edge(f, t, e);
                    if bc.block != h {
                        continue;
                    }
                    back = true;
                    let a = strip(f, f.list(bc.args)[pi]);
                    let Some(&InstData::Binary { op: BinaryOp::Iadd, args: [x, y] }) = f.value_inst_data(a) else { return false };
                    let k = if strip(f, x) == p {
                        y
                    } else if strip(f, y) == p {
                        x
                    } else {
                        return false;
                    };
                    if iconst_of(f, k).is_none_or(|(_, c)| c == 0) {
                        return false;
                    }
                }
            }
            back && f.block_insts(h).iter().any(|&i| matches!(*f.inst(i), InstData::Load { addr, .. } if strip(f, addr) == p))
        });
        if !progress {
            continue;
        }
        // Redirect the entry edges to the exit.
        let preds: SmallVec<[Block; 4]> = cfg.preds(h).iter().copied().filter(|p| !in_loop.contains(p.index())).collect();
        for p in preds {
            let Some(t) = f.terminator(p) else { continue };
            for e in 0..num_edges(f, t) {
                if edge(f, t, e).block == h {
                    let bc = f.block_call(eb, &eargs);
                    *edge_mut(f, t, e) = bc;
                }
            }
        }
        return true;
    }
    false
}
