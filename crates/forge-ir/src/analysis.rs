//! Control-flow analyses shared by the optimizer and the code generators:
//! predecessor lists, reverse post-order, dominator tree, natural loops.

use smallvec::SmallVec;

use crate::entity::*;
use crate::function::Function;

/// Predecessor/successor lists for the blocks in the layout.
#[derive(Clone, Debug, Default)]
pub struct Cfg {
    pub preds: Vec<SmallVec<[Block; 2]>>,
    pub succs: Vec<SmallVec<[Block; 2]>>,
}

impl Cfg {
    pub fn compute(f: &Function) -> Cfg {
        let n = f.blocks.len();
        let mut cfg = Cfg { preds: vec![SmallVec::new(); n], succs: vec![SmallVec::new(); n] };
        for &b in &f.layout {
            for s in f.successors(b) {
                if !cfg.succs[b.index()].contains(&s) {
                    cfg.succs[b.index()].push(s);
                    cfg.preds[s.index()].push(b);
                }
            }
        }
        cfg
    }
    #[inline]
    pub fn preds(&self, b: Block) -> &[Block] {
        &self.preds[b.index()]
    }
    #[inline]
    pub fn succs(&self, b: Block) -> &[Block] {
        &self.succs[b.index()]
    }
}

/// Reverse post-order of the blocks reachable from the entry.
pub fn reverse_postorder(f: &Function, cfg: &Cfg) -> Vec<Block> {
    let Some(entry) = f.entry_block() else { return Vec::new() };
    let mut visited = BitSet::new(f.blocks.len());
    let mut post = Vec::with_capacity(f.layout.len());
    // Iterative DFS: (block, next successor index)
    let mut stack: Vec<(Block, usize)> = vec![(entry, 0)];
    visited.insert(entry.index());
    while let Some(&mut (b, ref mut i)) = stack.last_mut() {
        let succs = cfg.succs(b);
        if *i < succs.len() {
            let s = succs[*i];
            *i += 1;
            if visited.insert(s.index()) {
                stack.push((s, 0));
            }
        } else {
            post.push(b);
            stack.pop();
        }
    }
    post.reverse();
    post
}

/// Dominator tree (Cooper, Harvey & Kennedy, "A Simple, Fast Dominance Algorithm").
#[derive(Clone, Debug, Default)]
pub struct DomTree {
    /// Immediate dominator; `INVALID` for the entry and unreachable blocks.
    pub idom: Vec<Block>,
    /// RPO index per block; `u32::MAX` if unreachable.
    pub rpo_index: Vec<u32>,
    pub rpo: Vec<Block>,
    /// Dominator-tree children.
    pub children: Vec<SmallVec<[Block; 2]>>,
    /// Pre/post DFS numbers on the dominator tree for O(1) `dominates`.
    pre: Vec<u32>,
    post: Vec<u32>,
}

impl DomTree {
    pub fn compute(f: &Function, cfg: &Cfg) -> DomTree {
        let n = f.blocks.len();
        let rpo = reverse_postorder(f, cfg);
        let mut rpo_index = vec![u32::MAX; n];
        for (i, &b) in rpo.iter().enumerate() {
            rpo_index[b.index()] = i as u32;
        }
        let mut idom = vec![Block::INVALID; n];
        if rpo.is_empty() {
            return DomTree { idom, rpo_index, rpo, children: vec![SmallVec::new(); n], pre: vec![0; n], post: vec![0; n] };
        }
        let entry = rpo[0];
        idom[entry.index()] = entry;
        let intersect = |idom: &[Block], mut a: Block, mut b: Block| {
            while a != b {
                while rpo_index[a.index()] > rpo_index[b.index()] {
                    a = idom[a.index()];
                }
                while rpo_index[b.index()] > rpo_index[a.index()] {
                    b = idom[b.index()];
                }
            }
            a
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &rpo[1..] {
                let mut new_idom = Block::INVALID;
                for &p in cfg.preds(b) {
                    if rpo_index[p.index()] == u32::MAX || !idom[p.index()].is_valid() {
                        continue;
                    }
                    new_idom = if new_idom.is_valid() { intersect(&idom, p, new_idom) } else { p };
                }
                if new_idom != idom[b.index()] {
                    idom[b.index()] = new_idom;
                    changed = true;
                }
            }
        }
        idom[entry.index()] = Block::INVALID;
        let mut children: Vec<SmallVec<[Block; 2]>> = vec![SmallVec::new(); n];
        for &b in &rpo[1..] {
            children[idom[b.index()].index()].push(b);
        }
        // DFS numbering.
        let mut pre = vec![0u32; n];
        let mut post = vec![0u32; n];
        let mut counter = 0u32;
        let mut stack: Vec<(Block, usize)> = vec![(entry, 0)];
        pre[entry.index()] = counter;
        counter += 1;
        while let Some(&mut (b, ref mut i)) = stack.last_mut() {
            if *i < children[b.index()].len() {
                let c = children[b.index()][*i];
                *i += 1;
                pre[c.index()] = counter;
                counter += 1;
                stack.push((c, 0));
            } else {
                post[b.index()] = counter;
                counter += 1;
                stack.pop();
            }
        }
        DomTree { idom, rpo_index, rpo, children, pre, post }
    }

    #[inline]
    pub fn is_reachable(&self, b: Block) -> bool {
        self.rpo_index[b.index()] != u32::MAX
    }

    #[inline]
    pub fn idom(&self, b: Block) -> Option<Block> {
        let d = self.idom[b.index()];
        d.is_valid().then_some(d)
    }

    /// True if `a` dominates `b` (reflexive). Unreachable blocks are
    /// dominated by everything.
    #[inline]
    pub fn dominates(&self, a: Block, b: Block) -> bool {
        if !self.is_reachable(b) {
            return true;
        }
        if !self.is_reachable(a) {
            return false;
        }
        self.pre[a.index()] <= self.pre[b.index()] && self.post[b.index()] <= self.post[a.index()]
    }
}

#[derive(Clone, Debug)]
pub struct Loop {
    pub header: Block,
    /// Blocks in the loop body (including the header and nested loops).
    pub blocks: Vec<Block>,
    pub parent: Option<u32>,
    pub depth: u32,
}

/// Natural loops discovered from back edges.
#[derive(Clone, Debug, Default)]
pub struct LoopInfo {
    pub loops: Vec<Loop>,
    /// Innermost loop containing each block.
    pub block_loop: Vec<Option<u32>>,
}

impl LoopInfo {
    pub fn compute(f: &Function, cfg: &Cfg, dt: &DomTree) -> LoopInfo {
        let n = f.blocks.len();
        let mut loops: Vec<Loop> = Vec::new();
        // Headers in RPO order -> outer loops discovered before inner ones.
        for &h in &dt.rpo {
            let latches: SmallVec<[Block; 2]> =
                cfg.preds(h).iter().copied().filter(|&p| dt.is_reachable(p) && dt.dominates(h, p)).collect();
            if latches.is_empty() {
                continue;
            }
            let mut in_loop = BitSet::new(n);
            in_loop.insert(h.index());
            let mut work: Vec<Block> = latches.to_vec();
            let mut blocks = vec![h];
            while let Some(b) = work.pop() {
                if in_loop.insert(b.index()) {
                    blocks.push(b);
                    for &p in cfg.preds(b) {
                        if dt.is_reachable(p) {
                            work.push(p);
                        }
                    }
                }
            }
            loops.push(Loop { header: h, blocks, parent: None, depth: 1 });
        }
        let sets: Vec<BitSet> = loops
            .iter()
            .map(|l| {
                let mut s = BitSet::new(n);
                l.blocks.iter().for_each(|b| {
                    s.insert(b.index());
                });
                s
            })
            .collect();
        // Parent = smallest other loop containing the header.
        for li in 0..loops.len() {
            let h = loops[li].header;
            let mut parent: Option<u32> = None;
            for pj in 0..loops.len() {
                if pj != li && sets[pj].contains(h.index()) {
                    let better = match parent {
                        None => true,
                        Some(cur) => loops[cur as usize].blocks.len() > loops[pj].blocks.len(),
                    };
                    if better {
                        parent = Some(pj as u32);
                    }
                }
            }
            loops[li].parent = parent;
        }
        for li in 0..loops.len() {
            let mut d = 1;
            let mut p = loops[li].parent;
            while let Some(pi) = p {
                d += 1;
                p = loops[pi as usize].parent;
            }
            loops[li].depth = d;
        }
        // Innermost (deepest) loop per block.
        let mut block_loop: Vec<Option<u32>> = vec![None; n];
        for (li, l) in loops.iter().enumerate() {
            for &b in &l.blocks {
                let cur = block_loop[b.index()];
                if cur.is_none_or(|c| loops[c as usize].depth < l.depth) {
                    block_loop[b.index()] = Some(li as u32);
                }
            }
        }
        LoopInfo { loops, block_loop }
    }

    pub fn loop_depth(&self, b: Block) -> u32 {
        self.block_loop[b.index()].map_or(0, |l| self.loops[l as usize].depth)
    }
}
