//! Block layout.
//!
//! Keep a loop-aware reverse post-order for lowering and register allocation.
//! The separate emission order chains clearly hotter edges inside each loop,
//! rotates small loop tests behind their latches, and groups loop bodies.
//! Then repair missed fallthroughs by rotating small ranges. A repair must
//! reduce the static branch count without increasing estimated taken branches
//! or disturbing the hot/cold split and loop structure.

use std::ops::Range;

use forge_ir::analysis::{Cfg, DomTree, LoopInfo};
use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    layout(f, Some(cx.decls))
}

pub fn layout(f: &mut Function, decls: Option<&ModuleDecls>) -> bool {
    place_blocks(f, decls, true)
}

/// Set the order for lowering and register allocation.
pub fn layout_rpo(f: &mut Function, decls: Option<&ModuleDecls>) -> bool {
    place_blocks(f, decls, false)
}

fn place_blocks(f: &mut Function, decls: Option<&ModuleDecls>, place_for_emission: bool) -> bool {
    let Some(entry) = f.entry_block() else {
        return false;
    };
    // The lowering and emission orders use the same CFG and loop analysis.
    // Compute both before changing the layout, which invalidates the cache.
    let ana = crate::util::analyses_loops(f);
    let (cfg, dt, li) = (&ana.cfg, ana.dt(), ana.li());
    let subtrees = loop_subtrees(li);
    let stays = |b: Block, s: Block| match li.block_loop[b.index()] {
        None => true,
        Some(l) => li.block_loop[s.index()].is_some_and(|s| subtrees[l as usize].contains(&subtrees[s as usize].start)),
    };
    let mut base = postorder(entry, f.blocks.len(), cfg, &stays);
    let cold = compute_cold_with_cfg(f, decls, cfg, &base);
    base.reverse();
    // Entry remains first, even when the whole function is cold.
    let mut order = Vec::with_capacity(base.len());
    order.push(entry);
    order.extend(base[1..].iter().copied().filter(|b| !cold.contains(b.index())));
    order.extend(base[1..].iter().copied().filter(|b| cold.contains(b.index())));

    let mut changed = order != f.layout;
    if place_for_emission {
        let emit = if order.len() <= 2 { Vec::new() } else { emission_order(f, &order, cfg, dt, li, &cold, &stays) };
        changed |= emit != f.emit_order;
        f.emit_order = emit;
    }
    for b in cold.iter().filter(|&b| b != entry.index()) {
        changed |= !f.blocks[b].cold;
        f.blocks[b].cold = true;
    }
    f.layout = order;
    changed
}

pub fn compute_cold(f: &Function, decls: Option<&ModuleDecls>, post: &[Block]) -> BitSet {
    compute_cold_with_cfg(f, decls, &crate::util::analyses(f).cfg, post)
}

fn compute_cold_with_cfg(f: &Function, decls: Option<&ModuleDecls>, cfg: &Cfg, post: &[Block]) -> BitSet {
    let mut cold = BitSet::new(f.blocks.len());
    for &b in post {
        let insts = f.block_insts(b);
        if f.blocks[b.index()].cold
            || matches!(insts.last().map(|&i| f.inst(i)), Some(InstData::Trap { .. }))
            || insts.iter().any(|&i| match f.inst(i) {
                InstData::LandingPad => true,
                InstData::Call { callee, .. } => {
                    decls.is_some_and(|d| d.funcs.get(callee.index()).is_some_and(|d| d.cold || d.noreturn))
                }
                _ => false,
            })
        {
            cold.insert(b.index());
        }
    }
    // A block with successors becomes cold when its last hot successor
    // disappears. Visit each cold edge once, even around back edges.
    if !cold.is_empty() {
        let mut remaining = vec![0; f.blocks.len()];
        for &b in post {
            remaining[b.index()] = cfg.succs(b).len();
        }
        let mut work: Vec<_> = cold.iter().map(Block::new).collect();
        while let Some(b) = work.pop() {
            for &p in cfg.preds(b) {
                let count = &mut remaining[p.index()];
                if *count == 0 || cold.contains(p.index()) {
                    continue;
                }
                *count -= 1;
                if *count == 0 {
                    cold.insert(p.index());
                    work.push(p);
                }
            }
        }
    }
    cold
}

/// Number the loop forest in preorder for constant-time loop containment.
fn loop_subtrees(li: &LoopInfo) -> Vec<Range<usize>> {
    if li.loops.is_empty() {
        return Vec::new();
    }
    let root = li.loops.len();
    let mut children = vec![SmallVec::<[usize; 2]>::new(); root + 1];
    for (l, lp) in li.loops.iter().enumerate() {
        children[lp.parent.map_or(root, |p| p as usize)].push(l);
    }
    let mut subtrees = vec![0..0; root + 1];
    let mut stack = vec![root];
    let mut position = 0;
    while let Some(&l) = stack.last() {
        if let Some(child) = children[l].pop() {
            subtrees[child].start = position;
            position += 1;
            stack.push(child);
        } else {
            subtrees[l].end = position;
            stack.pop();
        }
    }
    subtrees
}

/// Visit the then-edge last, or the edge staying inside the loop if only one does.
fn postorder(entry: Block, n: usize, cfg: &Cfg, stays: &impl Fn(Block, Block) -> bool) -> Vec<Block> {
    let mut post = Vec::new();
    let mut seen = BitSet::new(n);
    let mut stack = vec![(entry, cfg.succs(entry).len())];
    seen.insert(entry.index());
    while let Some((b, remaining)) = stack.last_mut() {
        if *remaining == 0 {
            post.push(*b);
            stack.pop();
            continue;
        }
        *remaining -= 1;
        let succs = cfg.succs(*b);
        let k =
            if succs.len() == 2 && !stays(*b, succs[0]) && stays(*b, succs[1]) { 1 - *remaining } else { *remaining };
        let s = succs[k];
        if seen.insert(s.index()) {
            stack.push((s, cfg.succs(s).len()));
        }
    }
    post
}

type Fallthroughs = [(Block, f64); 2];

fn emission_order(
    f: &Function,
    base: &[Block],
    cfg: &Cfg,
    dt: &DomTree,
    li: &LoopInfo,
    cold: &BitSet,
    stays: &impl Fn(Block, Block) -> bool,
) -> Vec<Block> {
    let n = f.blocks.len();
    let entry = base[0];
    let mut rank = vec![0; n];
    for (k, &b) in dt.rpo.iter().enumerate() {
        rank[b.index()] = k;
    }
    let mut headers = BitSet::new(n);
    for lp in &li.loops {
        headers.insert(lp.header.index());
    }
    let mut freq = vec![0.0f64; n];
    freq[entry.index()] = 1.0;
    let mut fallthroughs = vec![[(Block::INVALID, 0.0); 2]; n];
    let mut best_in = if li.loops.is_empty() { Vec::new() } else { vec![(0.0f64, 0.0f64); n] };
    let mut loop_edges = Vec::new();
    for &b in &dt.rpo {
        // Spread each block's frequency over its successors once. Ignore
        // back edges and model an average of 16 trips per loop entry.
        let succs = cfg.succs(b);
        let inside = succs.iter().any(|&s| stays(b, s));
        let is_cold = cold.contains(b.index());
        let term = f.terminator(b).map(|t| *f.inst(t));
        let probability = |s: Block| {
            if (!is_cold && cold.contains(s.index()))
                || matches!(term, Some(InstData::Invoke { unwind, .. }) if unwind.block == s)
            {
                1e-4
            } else if inside && !stays(b, s) {
                1.0 / 15.0
            } else {
                1.0
            }
        };
        let total: f64 = succs.iter().map(|&s| probability(s)).sum();
        let incoming = freq[b.index()] * if headers.contains(b.index()) { 16.0 } else { 1.0 };
        let (first, second) = match term {
            Some(InstData::Jump { dest } | InstData::Invoke { normal: dest, .. }) => (dest.block, Block::INVALID),
            Some(InstData::Brif { then_dest, else_dest, .. }) => (then_dest.block, else_dest.block),
            // Short switches lower to compares in ascending label order. Either
            // outcome of the last compare can fall through. Larger switches
            // may dispatch through a jump table instead.
            Some(InstData::Switch { table, .. }) if f.switches[table.index()].cases.len() <= 3 => {
                let sw = &f.switches[table.index()];
                let last = sw.cases.iter().max_by_key(|(key, _)| *key).map_or(sw.default, |(_, dest)| *dest);
                (last.block, sw.default.block)
            }
            _ => (Block::INVALID, Block::INVALID),
        };
        for (k, &s) in succs.iter().enumerate() {
            let weight = incoming * (probability(s) / total);
            if rank[s.index()] > rank[b.index()] {
                freq[s.index()] += weight;
            }

            if s == first {
                fallthroughs[b.index()][0] = (s, weight);
            } else if s == second {
                fallthroughs[b.index()][1] = (s, weight);
            }

            let Some(l) = li.block_loop[s.index()] else {
                continue;
            };
            if s == entry || s == b {
                continue;
            }
            let (first, second) = &mut best_in[s.index()];
            if weight > *first {
                *second = *first;
                *first = weight;
            } else if weight > *second {
                *second = weight;
            }
            if li.block_loop[b.index()] == Some(l) && is_cold == cold.contains(s.index()) {
                loop_edges.push((weight, rank[b.index()], k, b, s));
            }
        }
    }

    let (mut order, rotated) = if li.loops.is_empty() {
        (base.to_vec(), BitSet::new(n))
    } else {
        // Keep the established loop heuristic. Only edges eligible for
        // chaining enter the sort, while all incoming edges compete.
        loop_edges.retain(|&(w, _, _, _, s)| {
            let (first, second) = best_in[s.index()];
            w >= 2.0 * if w >= first { second } else { first }
        });
        loop_edges.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
        let mut chains = Chains::new(n);
        for &(_, _, _, a, b) in &loop_edges {
            chains.join(a, b);
        }
        chains.emit(f, base, li, cold)
    };
    repair_fallthroughs(base, &mut order, li, cold, &rotated, &fallthroughs);
    order
}

struct Chains {
    next: Vec<Block>,
    prev: Vec<Block>,
    // During merges, only the head's tail and the tail's head are needed.
    head: Vec<Block>,
    tail: Vec<Block>,
}

impl Chains {
    fn new(n: usize) -> Self {
        Self {
            next: vec![Block::INVALID; n],
            prev: vec![Block::INVALID; n],
            head: (0..n).map(Block::new).collect(),
            tail: (0..n).map(Block::new).collect(),
        }
    }

    fn join(&mut self, a: Block, b: Block) {
        if self.next[a.index()].is_valid() || self.prev[b.index()].is_valid() {
            return;
        }
        let head = self.head[a.index()];
        if head == b {
            return;
        }
        let tail = self.tail[b.index()];
        self.next[a.index()] = b;
        self.prev[b.index()] = a;
        self.head[tail.index()] = head;
        self.tail[head.index()] = tail;
    }

    fn emit(mut self, f: &Function, base: &[Block], li: &LoopInfo, cold: &BitSet) -> (Vec<Block>, BitSet) {
        for &head in base.iter().filter(|b| !self.prev[b.index()].is_valid()) {
            let mut b = head;
            while b.is_valid() {
                self.head[b.index()] = head;
                b = self.next[b.index()];
            }
        }

        // A chain can contain the header of its own innermost loop. When
        // it ends at a latch jumping back to a small header test, emit the
        // test last so the latch falls into it.
        let mut rotate = vec![Block::INVALID; f.blocks.len()];
        let mut rotated = BitSet::new(f.blocks.len());
        for lp in &li.loops {
            let h = lp.header;
            if !self.next[h.index()].is_valid() || f.block_insts(h).len() > 8 || cold.contains(h.index()) {
                continue;
            }
            let Some(InstData::Brif { .. }) = f.terminator(h).map(|t| f.inst(t)) else {
                continue;
            };
            let head = self.head[h.index()];
            let tail = self.tail[head.index()];
            if matches!(f.terminator(tail).map(|t| f.inst(t)), Some(InstData::Jump { dest }) if dest.block == h) {
                rotate[head.index()] = h;
                rotated.insert(h.index());
            }
        }

        let mut placed = BitSet::new(f.blocks.len());
        let mut order = Vec::with_capacity(base.len());
        for &b in base {
            let head = self.head[b.index()];
            if !placed.insert(head.index()) {
                continue;
            }
            let header = rotate[head.index()];
            let mut b = head;
            while b.is_valid() {
                if b != header {
                    order.push(b);
                }
                b = self.next[b.index()];
            }
            if header.is_valid() {
                order.push(header);
            }
        }
        (group_loops(order, li, cold), rotated)
    }
}

/// Queue each loop at the position of its first hot block. Queuing child
/// loops as a unit also moves any interleaved exit stubs out of their spans.
fn group_loops(order: Vec<Block>, li: &LoopInfo, cold: &BitSet) -> Vec<Block> {
    enum Item {
        Block(Block),
        Loop(usize),
    }
    let root = li.loops.len();
    let mut groups = (0..=root).map(|_| Vec::new()).collect::<Vec<_>>();
    let mut queued = BitSet::new(root);
    // The entry has no predecessors and belongs to the root group.
    let (hot, cold) = order.split_at(1 + order[1..].partition_point(|b| !cold.contains(b.index())));
    for &b in hot {
        let mut l = li.block_loop[b.index()].map_or(root, |l| l as usize);
        groups[l].push(Item::Block(b));
        while l != root && queued.insert(l) {
            let parent = li.loops[l].parent.map_or(root, |p| p as usize);
            groups[parent].push(Item::Loop(l));
            l = parent;
        }
    }
    let mut result = Vec::with_capacity(order.len());
    let mut stack = vec![std::mem::take(&mut groups[root]).into_iter()];
    while let Some(group) = stack.last_mut() {
        match group.next() {
            Some(Item::Block(b)) => result.push(b),
            Some(Item::Loop(l)) => stack.push(std::mem::take(&mut groups[l]).into_iter()),
            None => {
                stack.pop();
            }
        }
    }
    result.extend_from_slice(cold);
    result
}

/// Repair a branch by rotating adjacent ranges. The ranges retain their
/// internal order, so only three boundaries can gain or lose a fallthrough.
fn repair_fallthroughs(
    base: &[Block],
    order: &mut [Block],
    li: &LoopInfo,
    cold: &BitSet,
    rotated: &BitSet,
    edges: &[Fallthroughs],
) {
    // Bound both the work per candidate and the disruption to code locality.
    const WINDOW: usize = 16;
    let mut pos = vec![0; edges.len()];
    for (k, &b) in order.iter().enumerate() {
        pos[b.index()] = k;
    }
    let weight = |a: Block, b: Block| edges[a.index()].iter().find_map(|&(s, w)| (s == b).then_some(w));
    let boundary = |order: &[Block], a: usize, b: usize| order.get(b).and_then(|&b| weight(order[a], b));
    for &a in base {
        if rotated.contains(a.index()) {
            continue;
        }
        let i = pos[a.index()];
        let targets = edges[a.index()];
        if !targets[0].0.is_valid() || boundary(order, i, i + 1).is_some() {
            continue;
        }
        let same_region = |b: Block| {
            li.block_loop[a.index()] == li.block_loop[b.index()] && cold.contains(a.index()) == cold.contains(b.index())
        };
        let mut best = None;
        let mut best_score = (0.0, 0, 0.0);
        for (b, w) in targets {
            if !b.is_valid() || b == a {
                continue;
            }
            let j = pos[b.index()];
            if j == 0 || i.abs_diff(j) >= WINDOW {
                continue;
            }
            let (first, mid, end) = if i < j {
                // Pull the target and its fallthrough chain up to the source.
                let mut end = j + 1;
                while end - i < WINDOW
                    && order.get(end).is_some_and(|&b| same_region(b))
                    && boundary(order, end - 1, end).is_some()
                {
                    end += 1;
                }
                (i + 1, j, end)
            } else {
                // Move the source and its fallthrough predecessors before
                // the target, which may have been visited earlier in RPO.
                let mut mid = i;
                while mid > j + 1 && same_region(order[mid - 1]) && boundary(order, mid - 1, mid).is_some() {
                    mid -= 1;
                }
                (j, mid, i + 1)
            };
            if !order[first..end].iter().copied().all(same_region) {
                continue;
            }
            // Keep rotated loop headers attached to their latches.
            if rotated.contains(order[first].index())
                || rotated.contains(order[mid].index())
                || order.get(end).is_some_and(|&b| rotated.contains(b.index()))
            {
                continue;
            }
            let before =
                [boundary(order, first - 1, first), boundary(order, mid - 1, mid), boundary(order, end - 1, end)];
            let after =
                [boundary(order, first - 1, mid), boundary(order, end - 1, first), boundary(order, mid - 1, end)];
            let saved = after.iter().flatten().count() as i32 - before.iter().flatten().count() as i32;
            let gain = after.iter().flatten().sum::<f64>() - before.iter().flatten().sum::<f64>();
            // Require a smaller static branch count and no increase in
            // estimated taken branches. On ties favor the hotter target.
            let score = (gain, saved, w);
            if saved > 0 && gain >= 0.0 && score > best_score {
                best = Some((first, mid, end));
                best_score = score;
            }
        }
        if let Some((first, mid, end)) = best {
            order[first..end].rotate_left(mid - first);
            for (k, &b) in order[first..end].iter().enumerate() {
                pos[b.index()] = first + k;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forge_ir::analysis::reverse_postorder;
    use forge_ir::{parse::parse_module, verify::verify_function};

    fn check_order(f: &Function, entry: Block, reachable: &[Block]) {
        for order in [&f.layout, &f.emit_order] {
            assert_eq!(order.first(), Some(&entry));
            assert_eq!(order.len(), reachable.len());
            let mut seen = BitSet::new(f.blocks.len());
            for &b in order {
                assert!(seen.insert(b.index()), "repeated {b}");
            }
            assert!(reachable.iter().all(|b| seen.contains(b.index())));
        }
    }

    fn lay_out(src: &str) -> (Function, Vec<Block>) {
        let mut module = parse_module(src).unwrap();
        let f = module.bodies.iter_mut().flatten().next().unwrap();
        verify_function(f, Some(&module.decls)).unwrap();
        let blocks = f.layout.clone();
        let reachable = reverse_postorder(f, &Cfg::compute(f));
        assert!(layout(f, Some(&module.decls)));
        check_order(f, blocks[0], &reachable);
        verify_function(f, Some(&module.decls)).unwrap();
        assert!(!layout(f, Some(&module.decls)), "layout changed on its second run");
        (std::mem::take(f), blocks)
    }

    fn next(f: &Function, b: Block) -> Option<Block> {
        let k = f.emit_order.iter().position(|&x| x == b).unwrap();
        f.emit_order.get(k + 1).copied()
    }

    #[test]
    fn repair_two_way_branches_with_shared_targets() {
        let (f, b) = lay_out(
            r#"
func @test(i32) export {
block0(v0: i32):
  brif v0, block1, block2
block1:
  brif v0, block3, block4
block2:
  brif v0, block3, block4
block3:
  return
block4:
  return
block5:
  return
}
"#,
        );
        assert_eq!(f.layout, b[..5]);
        assert_eq!(next(&f, b[1]), Some(b[3]));
        assert_eq!(next(&f, b[2]), Some(b[4]));
    }

    #[test]
    fn short_switch_falls_through_from_its_last_comparison() {
        // The first branch and the switch would both like to fall through
        // to block3. The switch can use block4 on either side of its final
        // comparison, even when the labels are listed out of order.
        for (default, cases) in [
            ("block4", "1: block3"),
            ("block4", "2: block3, 0: block5"),
            ("block3", "2: block4, 0: block5"),
        ] {
            let (f, b) = lay_out(&format!(
                r#"
func @test(i32) export {{
block0(v0: i32):
  brif v0, block1, block2
block1:
  jump block3
block2:
  switch v0, {default} [{cases}]
block3:
  return
block4:
  return
block5:
  trap 1
}}
"#
            ));
            assert_eq!(next(&f, b[1]), Some(b[3]), "{cases}: {:?}", f.emit_order);
            assert_eq!(next(&f, b[2]), Some(b[4]), "{cases}: {:?}", f.emit_order);
        }
    }

    #[test]
    fn call_and_invoke_fall_through_to_their_continuations() {
        for term in ["jump block3", "invoke block3, unwind block5"] {
            let (f, b) = lay_out(&format!(
                r#"
unwind
decl @work() import
func @test(i32) export {{
block0(v0: i32):
  brif v0, block1, block2
block1:
  call @work()
  {term}
block2:
  brif v0, block3, block4
block3:
  return
block4:
  return
block5:
  v1 = landingpad
  return
}}
"#
            ));
            assert_eq!(next(&f, b[1]), Some(b[3]));
            assert_eq!(next(&f, b[2]), Some(b[4]));
            if term.starts_with("invoke") {
                assert!(f.blocks[b[5].index()].cold);
                assert_eq!(f.emit_order.last(), Some(&b[5]));
            }
        }
    }

    #[test]
    fn diamond_keeps_the_entry_and_a_join_arm_falling_through() {
        let (f, b) = lay_out(
            r#"
decl @work(i32) import
func @test(i32) export {
block0(v0: i32):
  brif v0, block1, block2
block1:
  call @work(v0)
  jump block3
block2:
  call @work(v0)
  jump block3
block3:
  jump block4
block4:
  return
}
"#,
        );
        assert!(b[1..=2].contains(&next(&f, b[0]).unwrap()));
        assert!((next(&f, b[1]) == Some(b[3])) ^ (next(&f, b[2]) == Some(b[3])));
        assert_eq!(next(&f, b[3]), Some(b[4]));
    }

    #[test]
    fn move_predecessor_in_front_of_an_earlier_target() {
        let (f, b) = lay_out(
            r#"
func @test(i32) export {
block0(v0: i32):
  brif v0, block3, block1
block1:
  brif v0, block2, block3
block2:
  return
block3:
  jump block1
}
"#,
        );
        assert_eq!(f.layout, b);
        assert_eq!(f.emit_order, [b[0], b[3], b[1], b[2]]);
    }

    #[test]
    fn nested_loops_stay_contiguous_and_cold_exits_sink() {
        let (f, b) = lay_out(
            r#"
unwind
decl @work() import
decl @panic() import cold noreturn
func @test(i32) export {
block0(v0: i32):
  jump block1
block1:
  brif v0, block2, block7
block2:
  jump block3
block3:
  brif v0, block4, block6
block4:
  brif v0, block8, block5
block5:
  jump block3
block6:
  jump block1
block7:
  call @work()
  invoke block9, unwind block12
block8:
  return
block9:
  brif v0, block10, block11
block10:
  return
block11:
  brif v0, block13, block14
block12:
  v1 = landingpad
  return
block13:
  call @panic()
  return
block14:
  trap 1
}
"#,
        );
        assert!(b[1..=6].iter().all(|b| f.emit_order[1..=6].contains(b)));
        assert!(f.emit_order[1..=6].windows(3).any(|w| b[3..=5].iter().all(|b| w.contains(b))));
        assert_eq!(next(&f, b[5]), Some(b[3]));
        assert_eq!(next(&f, b[7]), Some(b[9]));
        for order in [&f.layout, &f.emit_order] {
            assert!(order[..11].iter().all(|b| !f.blocks[b.index()].cold));
            assert!(order[11..].iter().all(|b| f.blocks[b.index()].cold));
        }
        assert!(f.blocks[b[11].index()].cold, "all successors of block11 are cold");
    }

    #[test]
    fn large_cfg_with_many_repair_candidates() {
        const DIAMONDS: usize = 4096;
        let mut f = Function::default();
        f.sig.params.push(AbiParam::new(Type::I32));
        let blocks: Vec<_> = (0..=5 * DIAMONDS).map(|_| f.append_block()).collect();
        let cond = f.append_block_param(blocks[0], Type::I32);
        let dest = |block| BlockCall { block, args: ValueList::EMPTY };
        let mut term = |b, t| {
            let t = f.make_inst(t, &[]);
            f.append_inst(b, t);
        };
        for i in (0..5 * DIAMONDS).step_by(5) {
            let [entry, a, b, c, d, join] = blocks[i..i + 6] else { unreachable!() };
            term(entry, InstData::Brif { cond, then_dest: dest(a), else_dest: dest(b) });
            term(a, InstData::Jump { dest: dest(c) });
            term(b, InstData::Brif { cond, then_dest: dest(c), else_dest: dest(d) });
            term(c, InstData::Jump { dest: dest(join) });
            term(d, InstData::Jump { dest: dest(join) });
        }
        term(blocks[5 * DIAMONDS], InstData::Return { args: ValueList::EMPTY });
        assert!(layout(&mut f, None));
        check_order(&f, blocks[0], &blocks);
        verify_function(&f, None).unwrap();
        for (i, chunk) in f.emit_order.chunks_exact(5).enumerate() {
            let j = i * 5;
            assert_eq!(chunk, [blocks[j], blocks[j + 1], blocks[j + 3], blocks[j + 2], blocks[j + 4]]);
        }
    }
}
