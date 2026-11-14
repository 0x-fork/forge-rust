//! Block scheduling for floating-point division/square-root chains
//! (`fsched`).
//!
//! On Apple cores a ready floating-point operation that is not on the
//! critical path can delay one that is, even with ports idle (uops bind to
//! a port when dispatched). In a block with several divisions or square
//! roots (an unrolled n-body step), the code leading to them is the
//! critical path, and the IR order (one body pair after another) leaves
//! each chain waiting behind the previous pair's updates.
//!
//! Greedy list scheduling of such blocks:
//! * dependences: operands defined in the block, plus the original order
//!   among instructions with side effects or memory accesses; the
//!   terminator stays last;
//! * an instruction is a *head* if it is a division / square root or one
//!   of them uses it (transitively, in the block); ready heads go first,
//!   ties keep the original order;
//! * register pressure: while `CAP` or more values defined in the block are
//!   still waiting for in-block users, only ready instructions using one of
//!   them are picked (when there is one).
//!
//! Lowering follows IR order, so this is the machine order. Measured on
//! nbody (M4): 514M -> ~450M cycles for the same instructions; a cap of
//! 5-6 is best (larger spills, smaller serializes the chains).

use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::PassCtx;

const CAP: usize = 6;
const MAX_INSTS: usize = 2000;

fn expensive(d: &InstData) -> bool {
    matches!(
        d,
        InstData::Binary { op: BinaryOp::Fdiv, .. }
            | InstData::Unary { op: UnaryOp::Sqrt, .. }
            | InstData::VBinary { op: BinaryOp::Fdiv, .. }
            | InstData::VUnary { op: UnaryOp::Sqrt, .. }
    )
}

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    let mut changed = false;
    for b in f.layout.clone() {
        let insts = f.block_insts(b);
        if insts.len() < 8 || insts.len() > MAX_INSTS || insts.iter().filter(|&&i| expensive(f.inst(i))).count() < 2 {
            continue;
        }
        changed |= schedule(f, b);
    }
    changed
}

fn schedule(f: &mut Function, b: Block) -> bool {
    let insts: Vec<Inst> = f.block_insts(b).to_vec();
    let n = insts.len() - 1; // terminator excluded
    let pos: FxHashMap<Inst, usize> = insts.iter().enumerate().map(|(k, &i)| (i, k)).collect();
    // preds / users within the block.
    let mut preds: Vec<SmallVec<[usize; 4]>> = vec![SmallVec::new(); n];
    let mut users: Vec<SmallVec<[usize; 4]>> = vec![SmallVec::new(); n];
    // Values used by the terminator only do not count as pressure.
    let mut used_in_block = vec![0u32; n];
    let mut last_effect: Option<usize> = None;
    for k in 0..n {
        let i = insts[k];
        let mut ops: SmallVec<[Value; 4]> = SmallVec::new();
        f.for_each_arg(i, |v| ops.push(f.resolve(v)));
        for v in ops {
            if let Some(d) = f.value_inst(v)
                && let Some(&p) = pos.get(&d)
                && p < n
                && !preds[k].contains(&p)
            {
                preds[k].push(p);
                users[p].push(k);
                used_in_block[p] += 1;
            }
        }
        if !f.inst(i).is_pure() {
            if let Some(e) = last_effect
                && !preds[k].contains(&e)
            {
                preds[k].push(e);
            }
            last_effect = Some(k);
        }
    }
    // Effects chain: successors of each effect for readiness counting.
    let mut succs: Vec<SmallVec<[usize; 4]>> = vec![SmallVec::new(); n];
    for k in 0..n {
        for &p in &preds[k] {
            succs[p].push(k);
        }
    }
    let mut head = vec![false; n];
    for k in (0..n).rev() {
        head[k] = expensive(f.inst(insts[k])) || users[k].iter().any(|&u| head[u]);
    }
    let mut npred: Vec<usize> = preds.iter().map(|p| p.len()).collect();
    let mut remaining_users: Vec<u32> = used_in_block.clone();
    let mut ready: Vec<usize> = (0..n).filter(|&k| npred[k] == 0).collect();
    let mut live: usize = 0;
    let mut order: Vec<usize> = Vec::with_capacity(n);
    while !ready.is_empty() {
        let consumes = |k: usize| preds[k].iter().any(|&p| users[p].contains(&k) && remaining_users[p] > 0);
        let restrict = live >= CAP && ready.iter().any(|&k| consumes(k));
        let mut best: Option<usize> = None;
        for (ri, &k) in ready.iter().enumerate() {
            if restrict && !consumes(k) {
                continue;
            }
            let better = match best {
                None => true,
                Some(bi) => {
                    let j = ready[bi];
                    (head[k], std::cmp::Reverse(k)) > (head[j], std::cmp::Reverse(j))
                }
            };
            if better {
                best = Some(ri);
            }
        }
        let k = ready.swap_remove(best.unwrap());
        order.push(k);
        // Pressure bookkeeping.
        let mut seen: SmallVec<[usize; 4]> = SmallVec::new();
        for &p in &preds[k] {
            if users[p].contains(&k) && !seen.contains(&p) {
                seen.push(p);
                let c = users[p].iter().filter(|&&u| u == k).count() as u32;
                remaining_users[p] -= c.min(remaining_users[p]);
                if remaining_users[p] == 0 {
                    live -= 1;
                }
            }
        }
        if used_in_block[k] > 0 {
            live += 1;
        }
        for &s in &succs[k] {
            npred[s] -= 1;
            if npred[s] == 0 {
                ready.push(s);
            }
        }
    }
    debug_assert_eq!(order.len(), n);
    if order.len() != n || order.iter().enumerate().all(|(a, &k)| a == k) {
        return false;
    }
    let mut out: Vec<Inst> = order.iter().map(|&k| insts[k]).collect();
    out.push(insts[n]);
    f.blocks[b.index()].insts = out;
    true
}
