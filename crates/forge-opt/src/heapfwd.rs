//! Heap copies that are only read: read the original instead.
//!
//! ```text
//! p = call __rust_alloc(n, a)        (removed)
//! memcpy p, src, n                   (removed)
//! r = call memcmp(p, t, n)     =>    r = call memcmp(src, t, n)
//! call __rust_dealloc(p, n, a)       (removed)
//! ```
//! This is a `Box<str>`/`String` clone that is compared and dropped (syn's
//! `peek_keyword` clones the `Ident` under the cursor to compare it with a
//! keyword). Rust allows removing a matched allocation and deallocation, so
//! the copy can be dropped when:
//! * the pointer (through `nonnull`, block parameters whose other inputs are
//!   constants such as the dangling pointer of an empty copy, and constant
//!   offsets) is only filled by that one `memcpy`, read by loads and
//!   `memcmp`/`bcmp`, tested against null, and passed to `__rust_dealloc`;
//! * on every path from the copy to a read, nothing writes memory that may
//!   be `src` and nothing is called (so `src` is neither changed nor freed);
//! * `src` is available where the allocation was.
//!
//! LLVM keeps the copy: it does not know that `src` stays unchanged across
//! the uses, and treats `__rust_alloc` as opaque at that point.

use forge_ir::analysis::{Cfg, DomTree};
use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::alias::{AliasInfo, loc};
use crate::util::*;

fn callee_is(decls: &ModuleDecls, callee: FuncId, suffix: &str) -> bool {
    decls.func(callee).name.ends_with(suffix)
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let allocs: Vec<(Block, Inst)> = f
        .layout
        .iter()
        .flat_map(|&b| f.block_insts(b).iter().map(move |&i| (b, i)))
        .filter(|&(_, i)| matches!(*f.inst(i), InstData::Call { callee, .. } if callee_is(cx.decls, callee, "__rust_alloc")))
        .collect();
    if allocs.is_empty() {
        return false;
    }
    let mut changed = false;
    for (ab, ai) in allocs {
        changed |= try_one(f, cx, ab, ai);
    }
    changed
}

fn try_one(f: &mut Function, cx: &PassCtx, ab: Block, ai: Inst) -> bool {
    let decls = cx.decls;
    let InstData::Call { args, .. } = *f.inst(ai) else { return false };
    let aargs: SmallVec<[Value; 2]> = f.list(args).iter().map(|&v| f.resolve(v)).collect();
    if aargs.len() != 2 || !f.block_insts(ab).contains(&ai) {
        return false;
    }
    let p = f.first_result(ai);
    let size = aargs[0];
    // The copy-pointer set: p, nonnull/constant-offset views of it, and block
    // params whose incoming values are all in the set or constants.
    let mut set: Vec<Value> = vec![p];
    let mut changed_set = true;
    while changed_set {
        changed_set = false;
        for &b in &f.layout {
            for &i in f.block_insts(b) {
                if let InstData::Unary { op: UnaryOp::NonNull, arg, .. } = *f.inst(i)
                    && set.contains(&f.resolve(arg))
                    && !set.contains(&f.first_result(i))
                {
                    set.push(f.first_result(i));
                    changed_set = true;
                }
            }
            let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
            for (pi, &pv) in params.iter().enumerate() {
                if set.contains(&pv) {
                    continue;
                }
                let mut any = false;
                let mut all = true;
                for (_, term) in f.layout.iter().filter_map(|&x| f.terminator(x).map(|t| (x, t))) {
                    for e in 0..num_edges(f, term) {
                        let bc = edge(f, term, e);
                        if bc.block != b {
                            continue;
                        }
                        let a = f.resolve(f.list(bc.args)[pi]);
                        if set.contains(&a) {
                            any = true;
                        } else if iconst_of(f, a).is_none() {
                            all = false;
                        }
                    }
                }
                if any && all {
                    set.push(pv);
                    changed_set = true;
                }
            }
        }
    }
    let in_set = |f: &Function, v: Value| set.contains(&f.resolve(v));
    // Classify every use.
    let mut copy: Option<(Block, Inst, Value)> = None;
    let mut reads: Vec<(Block, Inst)> = Vec::new();
    let mut deallocs: Vec<(Block, Inst)> = Vec::new();
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            if i == ai {
                continue;
            }
            let d = *f.inst(i);
            let mut uses = 0;
            f.for_each_arg(i, |v| uses += usize::from(set.contains(&f.resolve(v))));
            if uses == 0 {
                continue;
            }
            match d {
                InstData::Unary { op: UnaryOp::NonNull, .. } => {}
                InstData::MemOp { kind: MemOpKind::Copy, args: [dst, src, n] } if in_set(f, dst) && !in_set(f, src) && f.resolve(n) == size => {
                    if copy.is_some() {
                        return false;
                    }
                    copy = Some((b, i, f.resolve(src)));
                }
                InstData::Load { addr, .. } if in_set(f, addr) => reads.push((b, i)),
                InstData::Call { callee, args } if callee_is(decls, callee, "memcmp") || callee_is(decls, callee, "bcmp") => {
                    let a: SmallVec<[Value; 3]> = f.list(args).iter().copied().collect();
                    if a.len() == 3 && in_set(f, a[2]) {
                        return false;
                    }
                    reads.push((b, i));
                }
                InstData::Call { callee, args } if callee_is(decls, callee, "__rust_dealloc") => {
                    let a: SmallVec<[Value; 3]> = f.list(args).iter().copied().collect();
                    if !in_set(f, a[0]) || a[1..].iter().any(|&v| in_set(f, v)) {
                        return false;
                    }
                    deallocs.push((b, i));
                }
                InstData::Brif { cond, .. } if in_set(f, cond) => {
                    // A null test; the edges may also pass the pointer on
                    // (into params of the set, checked above).
                    let t = edge(f, i, 0);
                    let e = edge(f, i, 1);
                    let bad = f.list(t.args).iter().chain(f.list(e.args)).any(|&v| in_set(f, v) && !param_target_in_set(f, i, v, &set));
                    if bad {
                        return false;
                    }
                }
                InstData::Jump { dest } => {
                    // Passing the pointer on: the param must be in the set.
                    for (k, &v) in f.list(dest.args).iter().enumerate() {
                        if in_set(f, v) && !set.contains(&f.block_params(dest.block)[k]) {
                            return false;
                        }
                    }
                }
                _ => return false,
            }
        }
    }
    let Some((cb, ci, src)) = copy else { return false };
    // `src` must be available at the allocation.
    let cfg = Cfg::compute(f);
    let dt = DomTree::compute(f, &cfg);
    if let Some(si) = f.value_inst(src) {
        let Some(sb) = f.layout.iter().copied().find(|&b| f.block_insts(b).contains(&si)) else { return false };
        if sb == ab {
            let ins = f.block_insts(ab);
            if ins.iter().position(|&x| x == si).unwrap() > ins.iter().position(|&x| x == ai).unwrap() {
                return false;
            }
        } else if !dt.dominates(sb, ab) {
            return false;
        }
    }
    // Every read must be after the copy, and no path from the copy to a read
    // may write `src` or call anything.
    let alias = AliasInfo::compute(f);
    let sl = loc(f, src, 0, u64::MAX);
    let nb = f.blocks.len();
    // Blocks reachable from the copy (after it) and blocks reaching a read.
    let mut fwd = vec![false; nb];
    let mut work: Vec<Block> = Vec::new();
    for s in cfg.succs(cb) {
        if !fwd[s.index()] {
            fwd[s.index()] = true;
            work.push(*s);
        }
    }
    while let Some(b) = work.pop() {
        for s in cfg.succs(b) {
            if !fwd[s.index()] {
                fwd[s.index()] = true;
                work.push(*s);
            }
        }
    }
    let mut bwd = vec![false; nb];
    for &(rb, _) in &reads {
        if !bwd[rb.index()] {
            bwd[rb.index()] = true;
            work.push(rb);
        }
    }
    while let Some(b) = work.pop() {
        for p in cfg.preds(b) {
            if !bwd[p.index()] {
                bwd[p.index()] = true;
                work.push(*p);
            }
        }
    }
    for &(rb, ri) in &reads {
        if rb == cb {
            let ins = f.block_insts(cb);
            if ins.iter().position(|&x| x == ri).unwrap() < ins.iter().position(|&x| x == ci).unwrap() {
                return false;
            }
        } else if !fwd[rb.index()] && rb != cb {
            return false;
        }
    }
    let is_read = |i: Inst| reads.iter().any(|&(_, r)| r == i);
    let bad = |f: &Function, i: Inst| -> bool {
        let d = f.inst(i);
        match *d {
            InstData::Store { addr, offset, value, .. } => alias.may_alias(&loc(f, addr, offset as i64, f.value_type(value).bytes() as u64), &sl),
            InstData::MemOp { args: [dst, _, _], .. } => alias.may_alias(&loc(f, dst, 0, u64::MAX), &sl),
            InstData::Call { .. } | InstData::CallIndirect { .. } => !is_read(i),
            ref d => d.writes_memory(),
        }
    };
    for &b in &f.layout {
        let on_path = (fwd[b.index()] || b == cb) && bwd[b.index()];
        if !on_path {
            continue;
        }
        let ins = f.block_insts(b);
        // In the copy's block only what follows the copy counts; in a block
        // that was not re-entered, what follows the last read does not.
        let start = if b == cb && !fwd[b.index()] { ins.iter().position(|&x| x == ci).unwrap() + 1 } else { 0 };
        let end = if fwd[b.index()] && cfg.succs(b).iter().any(|s| bwd[s.index()]) {
            ins.len()
        } else {
            ins.iter().rposition(|&x| is_read(x)).map_or(ins.len(), |k| k + 1)
        };
        for &i in &ins[start.min(end)..end] {
            if i != ci && bad(f, i) {
                return false;
            }
        }
    }
    // Rewrite: the copy is the source.
    let shim = {
        let ins = f.block_insts(ab);
        let k = ins.iter().position(|&x| x == ai).unwrap();
        (k > 0)
            .then(|| ins[k - 1])
            .filter(|&x| matches!(*f.inst(x), InstData::Call { callee, args } if f.list(args).is_empty() && callee_is(decls, callee, "__rust_no_alloc_shim_is_unstable_v2")))
    };
    f.blocks[ab.index()].insts.retain(|&x| x != ai && Some(x) != shim);
    f.blocks[cb.index()].insts.retain(|&x| x != ci);
    for (db, di) in deallocs {
        f.blocks[db.index()].insts.retain(|&x| x != di);
    }
    // Operands may still name aliases of the set: resolve them first.
    crate::util::resolve_aliases(f);
    let src = f.resolve(src);
    let layout = f.layout.clone();
    for b in layout {
        let ins: Vec<Inst> = f.block_insts(b).to_vec();
        for i in ins {
            let mut hit = false;
            f.for_each_arg(i, |v| hit |= set.contains(&f.resolve(v)));
            if hit {
                let m: Vec<Value> = set.clone();
                f.map_args(i, |v| if m.contains(&v) { src } else { v });
            }
        }
    }
    true
}

/// Whether `v`, passed on an edge of terminator `t`, lands in a param that is
/// in the set.
fn param_target_in_set(f: &Function, t: Inst, v: Value, set: &[Value]) -> bool {
    for e in 0..num_edges(f, t) {
        let bc = edge(f, t, e);
        for (k, &a) in f.list(bc.args).iter().enumerate() {
            if f.resolve(a) == f.resolve(v) && !set.contains(&f.block_params(bc.block)[k]) {
                return false;
            }
        }
    }
    true
}
