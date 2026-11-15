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

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::alias::{AliasInfo, loc};
use crate::util::*;

/// `callee` is the libc function or Rust allocator shim `name`: either the
/// plain symbol (libc imports, tests) or the allocator symbol mangled in
/// rustc's `__rustc` crate (`_R...7___rustc12___rust_alloc`). A user
/// function that happens to be named `memcmp` is mangled in its own crate
/// and does not match.
pub(crate) fn callee_is(decls: &ModuleDecls, callee: FuncId, name: &str) -> bool {
    let n = &decls.func(callee).name;
    if !n.ends_with(name) {
        return false;
    }
    if n.len() == name.len() {
        return true;
    }
    name.starts_with("__rust") && n.starts_with("_R") && n.contains("7___rustc") && n[..n.len() - name.len()].ends_with(&format!("{}_", name.len()))
}

/// Per-function index, rebuilt after each rewrite.
struct Index {
    /// Placed instructions using each value (resolved), with their block.
    users: rustc_hash::FxHashMap<Value, SmallVec<[(Block, Inst); 4]>>,
    /// Edges entering each block: (terminator, edge index).
    incoming: Vec<SmallVec<[(Inst, usize); 2]>>,
    /// Resolved lengths of constant-or-not `memcpy`s.
    copy_lens: rustc_hash::FxHashSet<Value>,
}

fn index(f: &Function) -> Index {
    let mut users: rustc_hash::FxHashMap<Value, SmallVec<[(Block, Inst); 4]>> = Default::default();
    let mut incoming: Vec<SmallVec<[(Inst, usize); 2]>> = vec![SmallVec::new(); f.blocks.len()];
    let mut copy_lens = rustc_hash::FxHashSet::default();
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| {
                let e = users.entry(f.resolve(v)).or_default();
                if e.last() != Some(&(b, i)) {
                    e.push((b, i));
                }
            });
            if let InstData::MemOp { kind: MemOpKind::Copy, args: [_, _, n] } = *f.inst(i) {
                copy_lens.insert(f.resolve(n));
            }
            if f.inst(i).is_terminator() {
                for e in 0..num_edges(f, i) {
                    incoming[edge(f, i, e).block.index()].push((i, e));
                }
            }
        }
    }
    Index { users, incoming, copy_lens }
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    // Every allocation must pass the filter below (a `memcpy` of its
    // size): without a `memcpy` there is no need to look the callees up.
    if !f.layout_insts().any(|(_, i)| matches!(f.inst(i), InstData::MemOp { kind: MemOpKind::Copy, .. })) {
        return false;
    }
    let allocs: Vec<(Block, Inst)> = f
        .layout
        .iter()
        .flat_map(|&b| f.block_insts(b).iter().map(move |&i| (b, i)))
        .filter(|&(_, i)| matches!(*f.inst(i), InstData::Call { callee, .. } if callee_is(cx.decls, callee, "__rust_alloc")))
        .collect();
    if allocs.is_empty() {
        return false;
    }
    // The filter of the loop below, before the uses are indexed: most
    // functions have no `memcpy` of an allocation's size.
    let mut lens = rustc_hash::FxHashSet::default();
    for (_, i) in f.layout_insts() {
        if let InstData::MemOp { kind: MemOpKind::Copy, args: [_, _, n] } = *f.inst(i) {
            lens.insert(f.resolve(n));
        }
    }
    let sized = |&(_, ai): &(Block, Inst)| match *f.inst(ai) {
        InstData::Call { args, .. } => f.list(args).first().is_some_and(|&size| lens.contains(&f.resolve(size))),
        _ => false,
    };
    if !allocs.iter().any(sized) {
        return false;
    }
    let mut ix = index(f);
    let mut changed = false;
    for (ab, ai) in allocs {
        // Cheap filter: some memcpy has the allocation's size as length.
        let InstData::Call { args, .. } = *f.inst(ai) else { continue };
        let Some(&size) = f.list(args).first() else { continue };
        if !ix.copy_lens.contains(&f.resolve(size)) {
            continue;
        }
        if try_one(f, cx, &ix, ab, ai) {
            changed = true;
            ix = index(f);
        }
    }
    changed
}

fn try_one(f: &mut Function, cx: &PassCtx, ix: &Index, ab: Block, ai: Inst) -> bool {
    let decls = cx.decls;
    let InstData::Call { args, .. } = *f.inst(ai) else { return false };
    let aargs: SmallVec<[Value; 2]> = f.list(args).iter().map(|&v| f.resolve(v)).collect();
    if aargs.len() != 2 || !f.block_insts(ab).contains(&ai) {
        return false;
    }
    let p = f.first_result(ai);
    let size = aargs[0];
    // The copy-pointer set: p, nonnull views of it, and block params whose
    // incoming values are all in the set or constants.
    let mut set: Vec<Value> = vec![p];
    let mut work: Vec<Value> = vec![p];
    let mut cand: Vec<Value> = Vec::new();
    loop {
        while let Some(v) = work.pop() {
            for &(_, i) in ix.users.get(&v).map(|u| u.as_slice()).unwrap_or(&[]) {
                match *f.inst(i) {
                    InstData::Unary { op: UnaryOp::NonNull, .. } => {
                        let r = f.first_result(i);
                        if !set.contains(&r) {
                            set.push(r);
                            work.push(r);
                        }
                    }
                    ref d if d.is_terminator() => {
                        for e in 0..num_edges(f, i) {
                            let bc = edge(f, i, e);
                            for (k, &a) in f.list(bc.args).iter().enumerate() {
                                if f.resolve(a) == v {
                                    let pv = f.block_params(bc.block)[k];
                                    if !set.contains(&pv) && !cand.contains(&pv) {
                                        cand.push(pv);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut grew = false;
        cand.retain(|&pv| {
            let Some(b) = f.layout.iter().copied().find(|&b| f.block_params(b).contains(&pv)) else { return false };
            let k = f.block_params(b).iter().position(|&x| x == pv).unwrap();
            let ok = ix.incoming[b.index()].iter().all(|&(t, e)| {
                let a = f.resolve(f.list(edge(f, t, e).args)[k]);
                set.contains(&a) || iconst_of(f, a).is_some()
            });
            if ok {
                set.push(pv);
                work.push(pv);
                grew = true;
            }
            !ok
        });
        if !grew {
            break;
        }
    }
    let in_set = |f: &Function, v: Value| set.contains(&f.resolve(v));
    // Classify every use.
    let mut copy: Option<(Block, Inst, Value)> = None;
    let mut reads: Vec<(Block, Inst)> = Vec::new();
    let mut deallocs: Vec<(Block, Inst)> = Vec::new();
    let mut seen_users: Vec<(Block, Inst)> = Vec::new();
    for v in &set {
        for &u in ix.users.get(v).map(|u| u.as_slice()).unwrap_or(&[]) {
            if !seen_users.contains(&u) {
                seen_users.push(u);
            }
        }
    }
    for (b, i) in seen_users {
        {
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
                InstData::Jump { .. } | InstData::Invoke { .. } => {
                    // Passing the pointer on: the param must be in the set.
                    for e in 0..num_edges(f, i) {
                        let dest = edge(f, i, e);
                        for (k, &v) in f.list(dest.args).iter().enumerate() {
                            if in_set(f, v) && !set.contains(&f.block_params(dest.block)[k]) {
                                return false;
                            }
                        }
                    }
                }
                _ => return false,
            }
        }
    }
    let Some((cb, ci, src)) = copy else { return false };
    // `src` must be available at the allocation.
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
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
    let alias = AliasInfo::compute_cx(f, cx);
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
            // A `no_write` callee neither changes nor frees `src`.
            InstData::Call { .. } | InstData::CallIndirect { .. } => !is_read(i) && crate::fnattr::inst_clobbers(cx, d),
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
