//! Block layout.
//!
//! * Derives coldness: blocks flagged `cold`, ending in `trap`, or calling a
//!   `cold`/`noreturn` function are cold; so is every block all of whose
//!   successors are cold. Derived cold flags are written back (a hint for
//!   the backend).
//! * Orders blocks by a reverse post-order that visits the `then` successor
//!   last, so it lands right after its branch (loop bodies follow their
//!   header, the taken side of a diamond falls through), then moves all cold
//!   blocks to the end. The entry block stays first.

use forge_ir::*;

use crate::PassCtx;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    layout(f, Some(cx.decls))
}

pub fn compute_cold(f: &Function, decls: Option<&ModuleDecls>, post: &[Block]) -> BitSet {
    let mut cold = BitSet::new(f.blocks.len());
    for &b in post {
        let insts = f.block_insts(b);
        let c = f.blocks[b.index()].cold
            || matches!(insts.last().map(|&i| f.inst(i)), Some(InstData::Trap { .. }))
            || insts.iter().any(|&i| match f.inst(i) {
                InstData::Call { callee, .. } => {
                    decls.is_some_and(|d| d.funcs.get(callee.index()).is_some_and(|d| d.cold || d.noreturn))
                }
                _ => false,
            });
        if c {
            cold.insert(b.index());
        }
    }
    // Backward propagation (post-order: successors first, except back edges).
    for _ in 0..2 {
        for &b in post {
            if cold.contains(b.index()) {
                continue;
            }
            let succs = f.successors(b);
            if !succs.is_empty() && succs.iter().all(|s| cold.contains(s.index())) {
                cold.insert(b.index());
            }
        }
    }
    cold
}

pub fn layout(f: &mut Function, decls: Option<&ModuleDecls>) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    // Post-order DFS visiting successors in reverse order (then-edge last).
    let n = f.blocks.len();
    let mut seen = BitSet::new(n);
    let mut post: Vec<Block> = Vec::with_capacity(f.layout.len());
    let mut stack: Vec<(Block, smallvec::SmallVec<[Block; 2]>)> = Vec::new();
    // `successors` is [then, else]; popping from the end visits `else`
    // first, so `then` is visited last and lands right after its branch.
    // Inside a loop, a successor that stays in the loop falls through
    // rather than one that leaves it.
    let cfg = forge_ir::analysis::Cfg::compute(f);
    let dt = forge_ir::analysis::DomTree::compute(f, &cfg);
    let li = forge_ir::analysis::LoopInfo::compute(f, &cfg, &dt);
    let stays = |b: Block, s: Block| match li.block_loop[b.index()] {
        None => true,
        Some(l) => {
            let mut x = li.block_loop[s.index()];
            while let Some(y) = x {
                if y == l {
                    return true;
                }
                x = li.loops[y as usize].parent;
            }
            false
        }
    };
    let succ_rev = |b: Block| {
        let mut s = f.successors(b);
        s.dedup();
        if s.len() == 2 && !stays(b, s[0]) && stays(b, s[1]) {
            s.swap(0, 1);
        }
        s
    };
    seen.insert(entry.index());
    stack.push((entry, succ_rev(entry)));
    while let Some((_, succs)) = stack.last_mut() {
        if let Some(s) = succs.pop() {
            if seen.insert(s.index()) {
                let ss = succ_rev(s);
                stack.push((s, ss));
            }
        } else {
            let (b, _) = stack.pop().unwrap();
            post.push(b);
        }
    }
    let cold = compute_cold(f, decls, &post);
    for b in cold.iter() {
        if Block::new(b) != entry {
            f.blocks[b].cold = true;
        }
    }
    let rpo: Vec<Block> = post.iter().rev().copied().collect();
    let mut new: Vec<Block> = Vec::with_capacity(rpo.len());
    new.push(entry);
    new.extend(rpo.iter().copied().filter(|&b| b != entry && !cold.contains(b.index())));
    new.extend(rpo.iter().copied().filter(|&b| b != entry && cold.contains(b.index())));
    let changed = new != f.layout;
    f.layout = new;
    changed
}
