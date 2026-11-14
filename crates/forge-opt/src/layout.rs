//! Block layout.
//!
//! * Derives coldness: blocks flagged `cold`, ending in `trap`, or calling a
//!   `cold`/`noreturn` function are cold; so is every block all of whose
//!   successors are cold. Derived cold flags are written back (a hint for
//!   the backend).
//! * `layout` (the order code generation and register allocation work in)
//!   is a reverse post-order visiting the `then` successor last, so it lands
//!   right after its branch, except that inside a loop the successor staying
//!   in the loop goes last; cold blocks move to the end.
//! * `emit_order` (the order blocks are emitted in) refines it inside loops
//!   by chaining the clearly hottest edges (Pettis-Hansen). Frequencies are
//!   static estimates: loop headers run 16 times per entry, a branch leaves
//!   its loop 1 time in 16, cold blocks never run, other branches split
//!   evenly. An edge is chained when it is at least twice as hot as any
//!   other edge into its target and joins the tail of one chain to the head
//!   of another in the same innermost loop. A small header test whose chain
//!   ends with the latch jumping back to it moves after the latch. Chains
//!   are emitted whole where their first block comes in `layout`. On a
//!   UTF-8 decode loop the ASCII path then runs straight from the test to
//!   the latch, with the multibyte branches after the loop (one taken
//!   branch per character instead of two). Chaining only inside loops and
//!   keeping `layout` for register allocation keeps the rest of the code
//!   where it was: spreading side blocks costs instruction-cache misses and
//!   longer live ranges.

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
    let a = layout_rpo(f, decls);
    let order = chain_order(f, decls);
    let changed = a || order != f.emit_order;
    f.emit_order = order;
    changed
}

/// The chained order (see the module docs) as a list of blocks.
fn chain_order(f: &Function, decls: Option<&ModuleDecls>) -> Vec<Block> {
    use forge_ir::analysis::{Cfg, DomTree, LoopInfo};
    let Some(entry) = f.entry_block() else { return Vec::new() };
    let n = f.blocks.len();
    let cfg = Cfg::compute(f);
    let dt = DomTree::compute(f, &cfg);
    let rpo: Vec<Block> = dt.rpo.clone();
    let post: Vec<Block> = rpo.iter().rev().copied().collect();
    let cold = compute_cold(f, decls, &post);
    if rpo.len() <= 2 {
        return Vec::new();
    }
    let li = LoopInfo::compute(f, &cfg, &dt);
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
    let succs = |b: Block| {
        let mut s = f.successors(b);
        s.dedup();
        let mut seen: smallvec::SmallVec<[Block; 4]> = smallvec::SmallVec::new();
        s.retain(|x| {
            if seen.contains(x) {
                false
            } else {
                seen.push(*x);
                true
            }
        });
        s
    };
    // Edge probabilities.
    let probs = |b: Block| -> smallvec::SmallVec<[(Block, f64); 4]> {
        let s = succs(b);
        let mut w: smallvec::SmallVec<[(Block, f64); 4]> = s
            .iter()
            .map(|&x| {
                let mut p = 1.0;
                if cold.contains(x.index()) && !cold.contains(b.index()) {
                    p = 1e-4;
                } else if !stays(b, x) && s.iter().any(|&y| y != x && stays(b, y)) {
                    p = 1.0 / 15.0;
                }
                (x, p)
            })
            .collect();
        let t: f64 = w.iter().map(|x| x.1).sum();
        for x in w.iter_mut() {
            x.1 /= t;
        }
        w
    };
    // Block frequencies, in reverse post-order (back edges ignored).
    let mut freq = vec![0.0f64; n];
    freq[entry.index()] = 1.0;
    let mut order = vec![u32::MAX; n];
    for (k, &b) in rpo.iter().enumerate() {
        order[b.index()] = k as u32;
    }
    for &b in &rpo {
        if b != entry {
            let mut x = 0.0;
            for &p in cfg.preds(b) {
                if order[p.index()] == u32::MAX || dt.dominates(b, p) {
                    continue;
                }
                x += freq[p.index()] * probs(p).iter().find(|e| e.0 == b).map_or(0.0, |e| e.1);
            }
            if li.loops.iter().any(|l| l.header == b) {
                x *= 16.0;
            }
            freq[b.index()] = x;
        }
    }
    // Hottest edges first.
    let mut edges: Vec<(f64, u32, u32, Block, Block)> = Vec::new();
    for &b in &rpo {
        for (k, (s, p)) in probs(b).into_iter().enumerate() {
            if s != entry && s != b {
                edges.push((freq[b.index()] * p, order[b.index()], k as u32, b, s));
            }
        }
    }
    // The heaviest other edge into each block: an edge is chained only when
    // it is clearly (2x) the most likely way in, so even splits keep the
    // base order.
    let mut best_in = vec![(0.0f64, 0.0f64); n];
    for &(w, _, _, _, s) in &edges {
        let e = &mut best_in[s.index()];
        if w > e.0 {
            e.1 = e.0;
            e.0 = w;
        } else if w > e.1 {
            e.1 = w;
        }
    }
    edges.retain(|&(w, _, _, _, s)| {
        let (b0, b1) = best_in[s.index()];
        let other = if w >= b0 { b1 } else { b0 };
        w >= 2.0 * other
    });
    edges.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    // Chains as linked lists: next/prev, chain id = head.
    let mut next = vec![u32::MAX; n];
    let mut prev = vec![u32::MAX; n];
    let mut tail_of = vec![u32::MAX; n];
    let mut head_of = vec![u32::MAX; n];
    for &b in &rpo {
        tail_of[b.index()] = b.0;
        head_of[b.index()] = b.0;
    }
    for &(_, _, _, a, b) in &edges {
        // a must be a tail, b a head, of different chains.
        if next[a.index()] != u32::MAX || prev[b.index()] != u32::MAX {
            continue;
        }
        let ha = head_of[a.index()];
        if ha == b.0 {
            continue;
        }
        // Do not let a cold block pull a hot one behind it, or the reverse;
        // only chain inside a loop (elsewhere the base order is kept: side
        // blocks moved far away cost instruction-cache misses).
        if cold.contains(a.index()) != cold.contains(b.index())
            || li.block_loop[a.index()].is_none()
            || li.block_loop[a.index()] != li.block_loop[b.index()]
        {
            continue;
        }
        next[a.index()] = b.0;
        prev[b.index()] = a.0;
        let tb = tail_of[b.index()];
        tail_of[ha as usize] = tb;
        let mut x = b.0;
        while x != u32::MAX {
            head_of[x as usize] = ha;
            x = next[x as usize];
        }
    }
    // Loop rotation: a small header test `H` whose chain continues into the
    // loop body and ends with the latch jumping back to `H` moves after the
    // latch, which then falls into the test (one branch per iteration).
    for l in &li.loops {
        let h = l.header;
        let hn = next[h.index()];
        if hn == u32::MAX || f.block_insts(h).len() > 8 || cold.contains(h.index()) {
            continue;
        }
        let Some(ht) = f.terminator(h) else { continue };
        let InstData::Brif { then_dest, else_dest, .. } = *f.inst(ht) else { continue };
        if then_dest.block.0 != hn && else_dest.block.0 != hn {
            continue;
        }
        let head = head_of[h.index()];
        let tail = tail_of[head as usize];
        let Some(tt) = f.terminator(Block(tail)) else { continue };
        let InstData::Jump { dest } = *f.inst(tt) else { continue };
        if dest.block != h || tail == h.0 {
            continue;
        }
        // Unlink h, append it after the tail.
        let p = prev[h.index()];
        prev[hn as usize] = p;
        let new_head = if p == u32::MAX { hn } else { head };
        if p != u32::MAX {
            next[p as usize] = hn;
        }
        next[tail as usize] = h.0;
        prev[h.index()] = tail;
        next[h.index()] = u32::MAX;
        let mut x = new_head;
        let mut last = x;
        while x != u32::MAX {
            head_of[x as usize] = new_head;
            last = x;
            x = next[x as usize];
        }
        tail_of[new_head as usize] = last;
    }
    // Emit in the base order (`layout`), each chain whole from its head
    // when its first block comes up.
    let mut new: Vec<Block> = Vec::with_capacity(rpo.len());
    let mut placed = BitSet::new(n);
    for &b in &f.layout {
        if placed.contains(b.index()) || order[b.index()] == u32::MAX {
            continue;
        }
        let mut x = head_of[b.index()];
        while x != u32::MAX {
            if !placed.contains(x as usize) {
                new.push(Block(x));
                placed.insert(x as usize);
            }
            x = next[x as usize];
        }
    }
    // Blocks outside a loop placed between its blocks (exit stubs: error
    // returns, `None` results) move after the loop's last block, so the
    // loop body stays contiguous. Innermost loops first.
    let mut loops_by_depth: Vec<usize> = (0..li.loops.len()).collect();
    loops_by_depth.sort_by_key(|&l| std::cmp::Reverse(li.loops[l].depth));
    for l in loops_by_depth {
        let mut inl = BitSet::new(n);
        for &b in &li.loops[l].blocks {
            inl.insert(b.index());
        }
        let Some(first) = new.iter().position(|b| inl.contains(b.index())) else { continue };
        let last = new.iter().rposition(|b| inl.contains(b.index())).unwrap();
        let stubs: Vec<Block> = new[first..=last].iter().copied().filter(|b| !inl.contains(b.index())).collect();
        if stubs.is_empty() {
            continue;
        }
        let body: Vec<Block> = new[first..=last].iter().copied().filter(|b| inl.contains(b.index())).collect();
        let mut rebuilt: Vec<Block> = new[..first].to_vec();
        rebuilt.extend(body);
        rebuilt.extend(stubs);
        rebuilt.extend_from_slice(&new[last + 1..]);
        new = rebuilt;
    }
    // The entry block must come first.
    if new[0] != entry {
        let k = new.iter().position(|&b| b == entry).unwrap();
        new.remove(k);
        new.insert(0, entry);
    }
    new
}

pub fn layout_rpo(f: &mut Function, decls: Option<&ModuleDecls>) -> bool {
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
