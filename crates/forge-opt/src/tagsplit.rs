//! Path splitting on enum tags.
//!
//! ```text
//! a: jump m(p, 0)            a: jump m(p, 0)
//! c: jump m(h, 2)            c: jump m'(h, 2)     (m' = copy of the region)
//! d: jump m(0, 255)          d: jump m''(0, 255)
//! m(x, tag): ...tag == 255?...tag == 2?...  (tested again and again below)
//! ```
//! When a merge block's parameter is a constant on some incoming edges and
//! the code it dominates tests that parameter several times (an inlined
//! enum: `Option<Ident>` whose `Ident` is itself an enum, matched, used,
//! then dropped by matching again), the dominated region is cloned for each
//! constant. In each copy the tag is a constant, so constant folding keeps
//! only that variant's path; the original keeps the non-constant edges.
//! Values from different variants then stop meeting in phis, which lets
//! later passes see, e.g., that a pointer reaching a `dealloc` is always the
//! one a clone allocated.
//!
//! The same split is made when the constant edges carry a fresh allocation
//! into a region that frees (see `fresh` below).

use forge_ir::analysis::DomTree;
use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::unroll::remap_inst;
use crate::util::*;

const MAX_REGION: usize = 400;
const MAX_COPIES: usize = 2;

/// Every edge of `edges` passes the result of a `__rust_alloc` (maybe as
/// `nonnull`) to the block.
fn edges_carry_alloc(f: &Function, decls: &ModuleDecls, edges: &[(Inst, usize)]) -> bool {
    edges.iter().all(|&(term, e)| {
        f.list(edge(f, term, e).args).iter().any(|&a| {
            let mut a = f.resolve(a);
            if let Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = f.value_inst_data(a) {
                a = f.resolve(arg);
            }
            matches!(f.value_inst_data(a), Some(&InstData::Call { callee, .. }) if crate::heapfwd::callee_is(decls, callee, "__rust_alloc"))
        })
    })
}

fn frees(f: &Function, decls: &ModuleDecls, blocks: &[Block]) -> bool {
    blocks.iter().any(|&b| f.block_insts(b).iter().any(|&i| matches!(*f.inst(i), InstData::Call { callee, .. } if crate::heapfwd::callee_is(decls, callee, "__rust_dealloc"))))
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let mut changed = false;
    let size = |f: &Function| f.layout.iter().map(|&b| f.block_insts(b).len()).sum::<usize>();
    let limit = size(f) * 3 / 2 + 200;
    for _ in 0..4 {
        if size(f) > limit || !split_one(f, cx.decls) {
            break;
        }
        changed = true;
        crate::run_pass("cfg_simplify", f, cx);
        crate::run_pass("instcombine", f, cx);
        crate::run_pass("dce", f, cx);
        crate::run_pass("cfg_simplify", f, cx);
    }
    changed
}

fn region(dt: &DomTree, b: Block) -> Vec<Block> {
    let mut out = vec![b];
    let mut k = 0;
    while k < out.len() {
        let x = out[k];
        out.extend(dt.children[x.index()].iter().copied());
        k += 1;
    }
    out
}

/// Number of tests (compare with a constant, branch, switch) of `t` or of
/// an extension/truncation of it inside `blocks`.
fn tests_of(f: &Function, blocks: &[Block], t: Value) -> usize {
    let mut views: SmallVec<[Value; 4]> = SmallVec::from_slice(&[t]);
    let mut n = 0;
    for _ in 0..2 {
        for &b in blocks {
            for &i in f.block_insts(b) {
                if let InstData::Unary { op: UnaryOp::Trunc | UnaryOp::Uext | UnaryOp::Sext, arg, .. } = *f.inst(i)
                    && views.contains(&f.resolve(arg))
                {
                    let r = f.first_result(i);
                    if !views.contains(&r) {
                        views.push(r);
                    }
                }
            }
        }
    }
    for &b in blocks {
        for &i in f.block_insts(b) {
            match *f.inst(i) {
                InstData::Icmp { args: [x, y], .. } => {
                    let (x, y) = (f.resolve(x), f.resolve(y));
                    if (views.contains(&x) && iconst_of(f, y).is_some()) || (views.contains(&y) && iconst_of(f, x).is_some()) {
                        n += 1;
                    }
                }
                InstData::Switch { arg, .. } | InstData::Brif { cond: arg, .. } if views.contains(&f.resolve(arg)) => n += 1,
                _ => {}
            }
        }
    }
    n
}

fn split_one(f: &mut Function, decls: &ModuleDecls) -> bool {
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    let entry = match f.entry_block() {
        Some(e) => e,
        None => return false,
    };
    let cleanup = if decls.unwind { forge_ir::unwind::cleanup_blocks(f) } else { Vec::new() };
    for &b in &f.layout.clone() {
        if b == entry || !dt.is_reachable(b) || cfg.preds(b).len() < 2 || f.block_params(b).is_empty() {
            continue;
        }
        // Not a loop header.
        if cfg.preds(b).iter().any(|&p| dt.dominates(b, p)) {
            continue;
        }
        let r = region(&dt, b);
        // The part of the region that runs without a panic: cleanup code
        // (and the `invoke`s that lead to it) neither counts against the
        // size limit nor motivates a split by testing the tag or freeing.
        let hot: Vec<Block> = r.iter().copied().filter(|x| !cleanup.get(x.index()).copied().unwrap_or(false)).collect();
        let size: usize =
            hot.iter().map(|&x| f.block_insts(x).len() - usize::from(matches!(f.terminator(x).map(|t| f.inst(t)), Some(InstData::Invoke { .. })))).sum();
        if size > MAX_REGION {
            continue;
        }
        let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
        for (ti, &t) in params.iter().enumerate() {
            // Constant incoming values, by edge.
            let mut groups: Vec<(u128, Vec<(Inst, usize)>)> = Vec::new();
            let mut nonconst = false;
            for &p in cfg.preds(b) {
                let Some(term) = f.terminator(p) else { continue };
                for e in 0..num_edges(f, term) {
                    let bc = edge(f, term, e);
                    if bc.block != b {
                        continue;
                    }
                    match iconst_of(f, f.list(bc.args)[ti]) {
                        Some((_, c)) => match groups.iter_mut().find(|g| g.0 == c) {
                            Some(g) => g.1.push((term, e)),
                            None => groups.push((c, vec![(term, e)])),
                        },
                        None => nonconst = true,
                    }
                }
            }
            if groups.is_empty() || (!nonconst && groups.len() < 2) || groups.len() > MAX_COPIES + usize::from(!nonconst) {
                continue;
            }
            // Tested again and again; or: these edges bring a fresh
            // allocation (the `Error` a constructor just built, with its
            // constant length) to a region that frees, where it meets
            // pointers of unknown origin. In its own copy `heap2stack`
            // sees the allocation and its deallocation alone.
            let fresh = || nonconst && frees(f, decls, &hot) && groups.iter().all(|g| edges_carry_alloc(f, decls, &g.1));
            if tests_of(f, &hot, t) < 2 && !fresh() {
                continue;
            }

            // Without non-constant edges, the original keeps the last group.
            let ncopies = if nonconst { groups.len() } else { groups.len() - 1 };
            for (_, edges) in groups.iter().take(ncopies) {
                let nb = clone_region(f, &r);
                for &(term, e) in edges {
                    edge_mut(f, term, e).block = nb;
                }
            }
            return true;
        }
    }
    false
}

/// Clones the blocks of a dominator subtree (first = its root); returns the
/// copy of the root. Edges leaving the region keep their targets.
fn clone_region(f: &mut Function, r: &[Block]) -> Block {
    clone_blocks(f, r)[&r[0]]
}

/// Clones `r` (edges between its blocks go to the copies, other edges keep
/// their targets); returns the block map.
pub(crate) fn clone_blocks(f: &mut Function, r: &[Block]) -> FxHashMap<Block, Block> {
    let mut bmap: FxHashMap<Block, Block> = FxHashMap::default();
    let mut vmap: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in r {
        let nb = f.create_block();
        f.blocks[nb.index()].cold = f.blocks[b.index()].cold;
        let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
        for p in params {
            let np = f.append_block_param(nb, f.value_type(p));
            vmap.insert(p, np);
        }
        bmap.insert(b, nb);
    }
    let mut new: Vec<Inst> = Vec::new();
    for &b in r {
        let nb = bmap[&b];
        let insts: Vec<Inst> = f.block_insts(b).to_vec();
        for i in insts {
            let d = *f.inst(i);
            let tys: SmallVec<[Type; 2]> = f.inst_results(i).map(|v| f.value_type(v)).collect();
            let ni = f.make_inst(d, &tys);
            let olds: SmallVec<[Value; 2]> = f.inst_results(i).collect();
            for (k, o) in olds.iter().enumerate() {
                let nr = f.result(ni, k);
                vmap.insert(*o, nr);
            }
            f.append_inst(nb, ni);
            new.push(ni);
        }
    }
    for ni in new {
        remap_inst(f, ni, &vmap);
        if f.inst(ni).is_terminator() {
            for e in 0..num_edges(f, ni) {
                let t = edge(f, ni, e).block;
                if let Some(&c) = bmap.get(&t) {
                    edge_mut(f, ni, e).block = c;
                }
            }
        }
    }
    let copies: Vec<Block> = r.iter().map(|b| bmap[b]).collect();
    f.layout.extend(copies);
    bmap
}
