//! Heap allocations that never leave the function: removed, or moved to
//! the stack.
//!
//! ```text
//! p = call __rust_alloc(40, 8)          s = stack_addr ss      (40 bytes)
//! brif p, ok, oom                       (folds: s is not null)
//! store x, p+8                     =>   store x, s+8
//! y = load p+8                          y = load s+8           (sroa: y = x)
//! call __rust_dealloc(p, 40, 8)         (removed)
//! ```
//! syn's speculative parsing builds an `Error` (a `Vec` of one message and
//! the message `String`) for every failed attempt and drops it at once;
//! `Rc`s and `Box`es of temporaries are the same. Rust lets a compiler
//! remove a matched allocation and deallocation, so when the pointer (through
//! `nonnull`, constant offsets and block parameters that only ever hold it)
//!
//! * is only loaded from, stored to, used by `memcpy`/`memmove`/`memset`,
//!   read by `memcmp`/`bcmp`, tested against null, handed to parameters a
//!   callee does not capture ([`crate::fnattr`]: it is then neither kept nor
//!   freed nor reallocated there), and passed to `__rust_dealloc`,
//!
//! the allocation is private to this activation of the function:
//!
//! * never read: the allocation, its writes and its deallocations are
//!   removed, whatever the size (a `String` built for an error message that
//!   is dropped unread);
//! * constant size of at most [`MAX_ONE`] bytes: it becomes a stack slot
//!   (at most [`MAX_TOTAL`] bytes per function, so frames of recursive
//!   parsers stay small). One slot is enough even in a loop: without a
//!   block parameter merging it with something else, a use always names the
//!   latest allocation, and the earlier ones are unreachable.
//!
//! An allocation that is not freed on some path is promoted as well: the
//! pointer does not outlive the call, so the leak is not observable.
//! `__rust_realloc` is an unknown use: growable buffers stay on the heap.

use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::heapfwd::callee_is;
use crate::util::*;

/// Largest allocation moved to the stack.
pub const MAX_ONE: u32 = 512;
/// Bytes of allocations moved to the stack per function.
pub const MAX_TOTAL: u32 = 4096;

type Users = FxHashMap<Value, SmallVec<[(Block, Inst); 4]>>;

fn users(f: &Function) -> (Users, Vec<SmallVec<[(Inst, usize); 2]>>) {
    let mut users: Users = Default::default();
    let mut incoming: Vec<SmallVec<[(Inst, usize); 2]>> = vec![SmallVec::new(); f.blocks.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| {
                let e = users.entry(f.resolve(v)).or_default();
                if e.last() != Some(&(b, i)) {
                    e.push((b, i));
                }
            });
            if f.inst(i).is_terminator() {
                for e in 0..num_edges(f, i) {
                    incoming[edge(f, i, e).block.index()].push((i, e));
                }
            }
        }
    }
    (users, incoming)
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let mut changed = false;
    // A promoted buffer exposes what was stored in it (the message of the
    // error): clean up and look again.
    for _ in 0..3 {
        if !run_once(f, cx) {
            break;
        }
        changed = true;
        crate::run_passes(&["sroa", "instcombine", "cse", "dse", "dce", "cfg_simplify"], f, cx);
    }
    changed
}

fn run_once(f: &mut Function, cx: &PassCtx) -> bool {
    let allocs: Vec<(Block, Inst)> = f
        .layout
        .iter()
        .flat_map(|&b| f.block_insts(b).iter().map(move |&i| (b, i)))
        .filter(|&(_, i)| matches!(*f.inst(i), InstData::Call { callee, .. } if callee_is(cx.decls, callee, "__rust_alloc")))
        .collect();
    if allocs.is_empty() {
        return false;
    }
    let (mut us, mut incoming) = users(f);
    let mut changed = false;
    for (ab, ai) in allocs {
        if try_one(f, cx, &us, &incoming, ab, ai) {
            changed = true;
            (us, incoming) = users(f);
        }
    }
    changed
}

fn try_one(f: &mut Function, cx: &PassCtx, us: &Users, incoming: &[SmallVec<[(Inst, usize); 2]>], ab: Block, ai: Inst) -> bool {
    let decls = cx.decls;
    let InstData::Call { args, .. } = *f.inst(ai) else { return false };
    let aargs: SmallVec<[Value; 2]> = f.list(args).iter().map(|&v| f.resolve(v)).collect();
    if aargs.len() != 2 || f.num_results(ai) != 1 || !f.block_insts(ab).contains(&ai) {
        return false;
    }
    let p = f.first_result(ai);
    let size = iconst_of(f, aargs[0]).map(|(_, s)| s);
    let align = iconst_of(f, aargs[1]).map(|(_, a)| a);
    // The pointer set, with the offset of each member from `p`: nonnull
    // views, constant offsets, and block params every incoming value of
    // which is one member (or the param itself).
    let mut set: FxHashMap<Value, i64> = Default::default();
    set.insert(p, 0);
    let mut work: Vec<Value> = vec![p];
    let mut cand: Vec<(Value, Block, usize)> = Vec::new();
    loop {
        while let Some(v) = work.pop() {
            let off = set[&v];
            for &(_, i) in us.get(&v).map(|u| u.as_slice()).unwrap_or(&[]) {
                match *f.inst(i) {
                    InstData::Unary { op: UnaryOp::NonNull, .. } => {
                        let r = f.first_result(i);
                        if set.insert(r, off).is_none() {
                            work.push(r);
                        }
                    }
                    InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                        let (x, y) = (f.resolve(x), f.resolve(y));
                        let k = if x == v { y } else { x };
                        let Some(k) = f.iconst_value(k) else { return false };
                        let Some(o) = off.checked_add(k) else { return false };
                        let r = f.first_result(i);
                        if set.insert(r, o).is_none() {
                            work.push(r);
                        }
                    }
                    ref d if d.is_terminator() => {
                        for e in 0..num_edges(f, i) {
                            let bc = edge(f, i, e);
                            for (k, &a) in f.list(bc.args).iter().enumerate() {
                                if f.resolve(a) == v {
                                    let pv = f.block_params(bc.block)[k];
                                    if !set.contains_key(&pv) && !cand.iter().any(|c| c.0 == pv) {
                                        cand.push((pv, bc.block, k));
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
        cand.retain(|&(pv, b, k)| {
            let mut off: Option<i64> = None;
            let ok = incoming[b.index()].iter().all(|&(t, e)| {
                let a = f.resolve(f.list(edge(f, t, e).args)[k]);
                if a == pv {
                    return true;
                }
                match set.get(&a) {
                    Some(&o) if off.is_none_or(|x| x == o) => {
                        off = Some(o);
                        true
                    }
                    _ => false,
                }
            });
            match (ok, off) {
                (true, Some(o)) => {
                    set.insert(pv, o);
                    work.push(pv);
                    grew = true;
                    false
                }
                _ => true,
            }
        });
        if !grew {
            break;
        }
    }
    if !cand.is_empty() {
        // Merged with another pointer somewhere.
        return false;
    }
    // Classify every use.
    let in_set = |f: &Function, v: Value| set.contains_key(&f.resolve(v));
    let off_of = |f: &Function, v: Value| set.get(&f.resolve(v)).copied();
    let in_bounds = |o: i64, n: u64| size.is_none_or(|s| o >= 0 && (o as u128) + (n as u128) <= s);
    let mut read = false;
    let mut writes: Vec<(Block, Inst)> = Vec::new();
    let mut deallocs: Vec<(Block, Inst)> = Vec::new();
    let mut seen: Vec<(Block, Inst)> = Vec::new();
    for v in set.keys() {
        for &u in us.get(v).map(|u| u.as_slice()).unwrap_or(&[]) {
            if !seen.contains(&u) {
                seen.push(u);
            }
        }
    }
    // (Hash order above: sort for determinism of the removal order.)
    seen.sort_unstable_by_key(|&(b, i)| (b.index(), i.index()));
    for &(b, i) in &seen {
        if i == ai {
            return false;
        }
        match *f.inst(i) {
            InstData::Unary { op: UnaryOp::NonNull, .. } | InstData::Binary { op: BinaryOp::Iadd, .. } => {}
            InstData::Load { ty, addr, offset, .. } => {
                let Some(o) = off_of(f, addr) else { return false };
                if !in_bounds(o + offset as i64, ty.bytes() as u64) {
                    return false;
                }
                read = true;
            }
            InstData::Store { value, addr, offset, .. } => {
                if in_set(f, value) {
                    return false;
                }
                let Some(o) = off_of(f, addr) else { return false };
                if !in_bounds(o + offset as i64, f.value_type(value).bytes() as u64) {
                    return false;
                }
                writes.push((b, i));
            }
            InstData::MemOp { kind, args: [dst, src, n] } => {
                if in_set(f, n) || (kind == MemOpKind::Set && in_set(f, src)) {
                    return false;
                }
                let len = iconst_of(f, n).map(|(_, n)| n as u64);
                for a in [dst, src] {
                    if let Some(o) = off_of(f, a) {
                        if !in_bounds(o, len.unwrap_or(0)) {
                            return false;
                        }
                    }
                }
                if kind != MemOpKind::Set && in_set(f, src) {
                    read = true;
                }
                if in_set(f, dst) {
                    writes.push((b, i));
                }
            }
            InstData::Icmp { cc: IntCC::Eq | IntCC::Ne, args: [x, y] } => {
                // Only against null (folds once the pointer is known).
                let other = if in_set(f, x) { y } else { x };
                if in_set(f, other) || iconst_of(f, other).is_none_or(|(_, k)| k != 0) {
                    return false;
                }
            }
            InstData::Call { callee, args } => {
                let a: SmallVec<[Value; 4]> = f.list(args).iter().copied().collect();
                if callee_is(decls, callee, "__rust_dealloc") {
                    if a.len() != 3 || off_of(f, a[0]) != Some(0) || a[1..].iter().any(|&v| in_set(f, v)) {
                        return false;
                    }
                    deallocs.push((b, i));
                } else if is_mem_compare(decls, callee) {
                    if a.len() != 3 || in_set(f, a[2]) {
                        return false;
                    }
                    read = true;
                } else {
                    let Some(s) = crate::fnattr::summary_of(cx, callee) else { return false };
                    for (k, &v) in a.iter().enumerate() {
                        if in_set(f, v) && !s.arg_nocapture(k) {
                            return false;
                        }
                    }
                    read = true;
                }
            }
            InstData::Brif { cond, .. } => {
                // A null test; the edges may pass the pointer on to params
                // of the set (everything else was left in `cand`).
                let _ = cond;
            }
            InstData::Jump { .. } => {}
            _ => return false,
        }
    }
    let shim = {
        let ins = f.block_insts(ab);
        let k = ins.iter().position(|&x| x == ai).unwrap();
        (k > 0)
            .then(|| ins[k - 1])
            .filter(|&x| matches!(*f.inst(x), InstData::Call { callee, args } if f.list(args).is_empty() && callee_is(decls, callee, "__rust_no_alloc_shim_is_unstable_v2")))
    };
    let ty = f.value_type(p);
    let new = if !read {
        // Never read: drop the writes too; what is left of the pointer are
        // null tests, and it is not null.
        for &(b, i) in &writes {
            f.blocks[b.index()].insts.retain(|&x| x != i);
        }
        let k = align.filter(|&a| a != 0).unwrap_or(1);
        let Some((ci, c)) = make_const(f, ty, k) else { return false };
        let at = f.block_insts(ab).iter().position(|&x| x == ai).unwrap();
        f.blocks[ab.index()].insts.insert(at, ci);
        c
    } else {
        let (Some(size), Some(align)) = (size, align) else { return false };
        if size == 0 || size > MAX_ONE as u128 || align > 16 || !align.is_power_of_two() {
            return false;
        }
        let size = size as u32;
        if f.heap_promoted + size > MAX_TOTAL {
            return false;
        }
        f.heap_promoted += size;
        let slot = f.create_stack_slot(size, (align as u32).max(8));
        let (si, s) = make1(f, InstData::StackAddr { slot, offset: 0 }, ty);
        let at = f.block_insts(ab).iter().position(|&x| x == ai).unwrap();
        f.blocks[ab.index()].insts.insert(at, si);
        s
    };
    f.blocks[ab.index()].insts.retain(|&x| x != ai && Some(x) != shim);
    for (b, i) in deallocs {
        f.blocks[b.index()].insts.retain(|&x| x != i);
    }
    f.replace_uses(p, new);
    resolve_aliases(f);
    true
}

/// libc `memcmp`/`bcmp`: read their two pointers, keep neither.
fn is_mem_compare(decls: &ModuleDecls, callee: FuncId) -> bool {
    callee_is(decls, callee, "memcmp") || callee_is(decls, callee, "bcmp")
}
