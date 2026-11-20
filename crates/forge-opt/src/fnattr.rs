//! Interprocedural function attributes, inferred bottom-up.
//!
//! A [`Summary`] says what a call of a function can do to the memory its
//! caller knows about, *if the call returns*:
//! * `no_write`: nothing the caller can observe is written (the function
//!   stores only into its own stack slots), nothing is freed, and no atomic
//!   operation or fence runs (those synchronize with other threads, which
//!   may have written). Memory facts of the caller survive the call. The
//!   call is NOT pure: it may read memory, trap, abort or never return, so
//!   it is never removed, duplicated or moved.
//! * `nocapture` (bit per parameter): the pointer passed there is only used
//!   during the call. It is not stored, returned, turned into anything but
//!   an address (compares aside), or handed to a callee that might keep it.
//!   A stack slot whose address only goes to such parameters is accessed by
//!   the function's own loads/stores and by those calls, nothing else.
//! * `readonly` (bit per parameter, implies `nocapture`): additionally
//!   nothing is written through the pointer.
//!
//! The summary of a function is computed from its body once the early
//! pipeline has run on it (so after its callees were inlined), in the
//! bottom-up order of [`crate::inline`]. A callee without a summary
//! (imported, indirect, or a cycle member that is not final yet) is assumed
//! to do anything; self-recursion is solved optimistically (greatest
//! fixpoint). Calls to `noreturn` functions are ignored: nothing runs after
//! them.

use std::sync::atomic::{AtomicU64, Ordering};

use forge_ir::*;

use crate::alias::{Base, decompose};
use crate::util::{edge, num_edges};

/// Parameters beyond this index are never `nocapture`/`readonly`.
pub const MAX_ARGS: usize = 30;

#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
pub struct Summary {
    pub no_write: bool,
    /// The (single, pointer) result is memory allocated by this call: an
    /// object that did not exist before it.
    pub ret_fresh: bool,
    pub nocapture: u32,
    pub readonly: u32,
}

impl Summary {
    #[inline]
    pub fn arg_nocapture(&self, k: usize) -> bool {
        k < MAX_ARGS && self.nocapture >> k & 1 != 0
    }
    /// Nothing is written through argument `k` (and it is not captured).
    #[inline]
    pub fn arg_readonly(&self, k: usize) -> bool {
        self.no_write && self.arg_nocapture(k) || k < MAX_ARGS && self.readonly >> k & 1 != 0
    }
    pub(crate) fn encode(self) -> u64 {
        VALID | (self.no_write as u64) << 62 | (self.ret_fresh as u64) << 61 | (self.nocapture as u64) | (self.readonly as u64) << MAX_ARGS
    }
    fn decode(x: u64) -> Option<Summary> {
        let m = (1u64 << MAX_ARGS) - 1;
        (x & VALID != 0).then_some(Summary {
            no_write: x >> 62 & 1 != 0,
            ret_fresh: x >> 61 & 1 != 0,
            nocapture: (x & m) as u32,
            readonly: (x >> MAX_ARGS & m) as u32,
        })
    }
}

const VALID: u64 = 1 << 63;

/// One summary slot per function of a module, filled as functions finish.
pub struct Summaries {
    v: Vec<AtomicU64>,
    /// What the signature alone promises ([`abi_nocapture`]).
    abi: Vec<u32>,
    /// Functions inferred never to unwind ([`body_nounwind`]); only filled
    /// in for modules with `panic=unwind`.
    nounwind: Vec<std::sync::atomic::AtomicBool>,
}

/// `f` cannot unwind into its caller: every call that is not an invoking
/// call (those unwind into a landing pad of `f`, whose own calls count) is
/// a direct call of a function that does not unwind (`known`, or `f`
/// itself). The landing pad of an invoking call that does not unwind is
/// never entered, and what only such pads lead to (their
/// `_Unwind_Resume`) is not looked at: drop glue that calls itself for a
/// boxed field invokes itself, to free the box if the inner drop unwinds.
pub fn body_nounwind(f: &Function, me: FuncId, decls: &ModuleDecls, known: &dyn Fn(FuncId) -> bool) -> bool {
    let quiet = |callee: FuncId| callee == me || decls.func(callee).nounwind || known(callee);
    let Some(entry) = f.entry_block() else { return true };
    let mut seen = vec![false; f.blocks.len()];
    seen[entry.index()] = true;
    let mut stack = vec![entry];
    while let Some(b) = stack.pop() {
        let invoking = f.invoking_call(b);
        for &i in f.block_insts(b) {
            match *f.inst(i) {
                InstData::Call { callee, .. } => {
                    if Some(i) != invoking && !quiet(callee) {
                        return false;
                    }
                }
                InstData::CallIndirect { .. } if Some(i) != invoking => return false,
                _ => {}
            }
        }
        let Some(t) = f.terminator(b) else { continue };
        let mut reach = |s: Block| {
            if !std::mem::replace(&mut seen[s.index()], true) {
                stack.push(s);
            }
        };
        match *f.inst(t) {
            InstData::Invoke { normal, unwind, .. } => {
                reach(normal.block);
                let silent = invoking.is_some_and(|c| matches!(*f.inst(c), InstData::Call { callee, .. } if quiet(callee)));
                if !silent {
                    reach(unwind.block);
                }
            }
            _ => f.for_each_dest(t, |bc| reach(bc.block)),
        }
    }
    true
}

/// [`body_nounwind`] for a whole module, cycles included (greatest fixpoint).
fn solve_nounwind(bodies: &[Option<Function>], decls: &ModuleDecls) -> Vec<bool> {
    let n = decls.funcs.len();
    let mut nu: Vec<bool> = (0..n).map(|i| bodies.get(i).is_some_and(|b| b.is_some())).collect();
    if !decls.unwind {
        return vec![false; n];
    }
    loop {
        let mut changed = false;
        for (i, b) in bodies.iter().enumerate() {
            let Some(b) = b else { continue };
            if nu[i] && !body_nounwind(b, FuncId::new(i), decls, &|g| nu[g.index()]) {
                nu[i] = false;
                changed = true;
            }
        }
        if !changed {
            return nu;
        }
    }
}

/// The parameters the ABI says are not captured: the return slot and
/// values passed by reference (`ArgPurpose`). This holds for any callee,
/// known or not.
pub fn abi_nocapture(sig: &Signature) -> u32 {
    let mut m = 0;
    for (k, p) in sig.params.iter().enumerate().take(MAX_ARGS) {
        if matches!(p.purpose, ArgPurpose::StructReturn | ArgPurpose::ByRef) {
            m |= 1 << k;
        }
    }
    m
}

impl Summaries {
    /// Empty table with the well-known imports filled in.
    pub fn new(decls: &ModuleDecls) -> Summaries {
        let v: Vec<AtomicU64> = decls.funcs.iter().map(|d| AtomicU64::new(well_known(d).map_or(0, Summary::encode))).collect();
        let abi = decls.funcs.iter().map(|d| abi_nocapture(&d.sig)).collect();
        let nounwind = decls.funcs.iter().map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
        Summaries { v, abi, nounwind }
    }
    pub fn set_nounwind(&self, f: FuncId) {
        self.nounwind[f.index()].store(true, Ordering::Release);
    }
    #[inline]
    pub fn nounwind(&self, f: FuncId) -> bool {
        self.nounwind.get(f.index()).is_some_and(|b| b.load(Ordering::Acquire))
    }
    pub fn set(&self, f: FuncId, mut s: Summary) {
        s.nocapture |= self.abi[f.index()];
        self.v[f.index()].store(s.encode(), Ordering::Release);
    }
    /// The summary of `f`, or what its signature promises.
    #[inline]
    pub fn get(&self, f: FuncId) -> Option<Summary> {
        Summary::decode(self.v.get(f.index())?.load(Ordering::Acquire)).or_else(|| self.abi_only(f))
    }
    #[inline]
    pub fn abi_only(&self, f: FuncId) -> Option<Summary> {
        let m = *self.abi.get(f.index())?;
        (m != 0).then_some(Summary { no_write: false, ret_fresh: false, nocapture: m, readonly: 0 })
    }
}

/// Can the effects of a call of `callee` be ignored because nothing of
/// the caller runs after it? True for a `noreturn` callee that cannot
/// unwind. With unwinding, the caller's cleanup code runs after a panic, so
/// only the standard library's panic entry points qualify: they format
/// their arguments (a location, `fmt::Arguments`, the value of a failed
/// `unwrap`) and copy what the payload needs before unwinding starts,
/// without writing through them or keeping them. A `-> !` function of the
/// program is analysed like any other call.
pub fn ignores_noreturn_call(decls: &ModuleDecls, callee: FuncId) -> bool {
    let d = decls.func(callee);
    d.noreturn && (!decls.may_unwind(callee) || is_std_panic_entry(&d.name))
}

/// The standard library's panic entry points, by (mangled) path.
fn is_std_panic_entry(name: &str) -> bool {
    const PARTS: [&str; 14] = [
        "9panicking",
        "13unwrap_failed",
        "13expect_failed",
        "18handle_alloc_error",
        "16slice_error_fail",
        "17len_mismatch_fail",
        "16index_order_fail",
        "18end_index_len_fail",
        "20start_index_len_fail",
        "22panic_already_borrowed",
        "30panic_already_mutably_borrowed",
        "13assert_failed",
        "18capacity_overflow",
        "_Unwind_Resume",
    ];
    (name.starts_with("_R") || name.starts_with("_ZN") || name == "_Unwind_Resume") && PARTS.iter().any(|p| name.contains(p))
}

/// Imported functions with known behaviour (exact symbols, see
/// `heapfwd::callee_is`): the libc readers, and the Rust allocation entry
/// points, which hand out fresh memory and write nothing a caller can name.
/// (`__rust_dealloc`/`__rust_realloc` free memory: not `no_write`.)
fn well_known(d: &FuncDecl) -> Option<Summary> {
    if d.linkage != Linkage::Import {
        return None;
    }
    let n = d.name.as_str();
    let all = (1u32 << d.sig.params.len().min(MAX_ARGS)) - 1;
    if matches!(n, "memcmp" | "bcmp" | "strlen") {
        return Some(Summary { no_write: true, ret_fresh: false, nocapture: all, readonly: all });
    }
    let rustc = |name: &str| n == name || n.starts_with("_R") && n.contains("7___rustc") && n.ends_with(&format!("{}_{}", name.len(), name));
    if rustc("__rust_alloc") || rustc("__rust_alloc_zeroed") {
        return Some(Summary { no_write: true, ret_fresh: true, nocapture: 0, readonly: 0 });
    }
    if rustc("__rust_no_alloc_shim_is_unstable_v2") {
        return Some(Summary { no_write: true, ret_fresh: false, nocapture: 0, readonly: 0 });
    }
    if rustc("__rust_realloc") {
        // The old block is gone; the result is a new object.
        return Some(Summary { no_write: false, ret_fresh: true, nocapture: 0, readonly: 0 });
    }
    None
}

/// What a pass may read of the table. During the bottom-up phase only
/// summaries that are guaranteed final are visible, so that the result does
/// not depend on thread timing: not the function's own, and not those of
/// functions the scheduler does not order (recursion heads: calls to them
/// from their cycle are not dependencies, and inlining spreads such calls).
#[derive(Copy, Clone)]
pub struct AttrView<'a> {
    pub table: &'a Summaries,
    /// `(unordered functions, the function being optimized)`; `None` once
    /// every summary is final.
    pub hidden: Option<(&'a BitSet, FuncId)>,
}

thread_local! {
    static QUERIES: std::cell::RefCell<Option<rustc_hash::FxHashSet<FuncId>>> = const { std::cell::RefCell::new(None) };
}

/// Track precisely which summaries a cached bottom-up pass consulted,
/// including indirect calls it resolved while rewriting the function.
pub(crate) fn track_queries<R>(f: impl FnOnce() -> R) -> (R, Vec<FuncId>) {
    struct Restore(Option<rustc_hash::FxHashSet<FuncId>>);
    impl Drop for Restore {
        fn drop(&mut self) { QUERIES.replace(self.0.take()); }
    }
    let _guard = Restore(QUERIES.replace(Some(Default::default())));
    let result = f();
    let reads = QUERIES.take().unwrap().into_iter().collect();
    (result, reads)
}

#[inline]
fn note_query(id: FuncId) {
    QUERIES.with_borrow_mut(|reads| {
        if let Some(reads) = reads { reads.insert(id); }
    });
}

impl AttrView<'_> {
    #[inline]
    pub fn get(&self, g: FuncId) -> Option<Summary> {
        note_query(g);
        if let Some((unordered, me)) = self.hidden
            && (g == me || unordered.contains(g.index()))
        {
            return self.table.abi_only(g);
        }
        self.table.get(g)
    }
    /// `g` was inferred never to unwind (same visibility rule).
    #[inline]
    pub fn nounwind(&self, g: FuncId) -> bool {
        note_query(g);
        if let Some((unordered, me)) = self.hidden
            && (g == me || unordered.contains(g.index()))
        {
            return false;
        }
        self.table.nounwind(g)
    }
}

/// The summary of `callee` for a pass (none without module context).
#[inline]
pub fn summary_of(cx: &crate::PassCtx, callee: FuncId) -> Option<Summary> {
    cx.attrs.as_ref().and_then(|a| a.get(callee))
}

/// Whether instruction `d` may write memory the function's caller-visible
/// facts are about, or synchronize with another thread: `writes_memory`
/// minus calls of `no_write` functions.
#[inline]
pub fn inst_clobbers(cx: &crate::PassCtx, d: &InstData) -> bool {
    match *d {
        InstData::Call { callee, .. } => !summary_of(cx, callee).is_some_and(|s| s.no_write),
        _ => d.writes_memory(),
    }
}

/// [`inst_clobbers`] for any instruction of a block.
pub fn block_clobbers(f: &Function, cx: &crate::PassCtx, b: Block) -> bool {
    f.block_insts(b).iter().any(|&i| inst_clobbers(cx, f.inst(i)))
}

/// Computes the summary of `f` (function `me`); `lookup` gives the
/// summaries of its callees that are final.
pub fn summarize(f: &Function, me: FuncId, decls: &ModuleDecls, lookup: &dyn Fn(FuncId) -> Option<Summary>) -> Option<Summary> {
    let entry = f.entry_block()?;
    let d = decls.func(me);
    let params = f.block_params(entry);
    if f.sig.variadic_from.is_some() || f.sig != d.sig || params.len() != f.sig.params.len() {
        return None;
    }
    let mut ptrs = 0u32;
    for (k, &p) in params.iter().enumerate().take(MAX_ARGS) {
        if f.value_type(p) == Type::PTR {
            ptrs |= 1 << k;
        }
    }
    // Taint: which pointer params each value is computed from.
    let mut taint = vec![0u32; f.values.len()];
    for (k, &p) in params.iter().enumerate().take(MAX_ARGS) {
        if ptrs >> k & 1 != 0 {
            taint[p.index()] = 1 << k;
        }
    }
    if ptrs != 0 {
        let mut rounds = 0;
        loop {
            let mut changed = false;
            for &b in &f.layout {
                for &i in f.block_insts(b) {
                    let d = f.inst(i);
                    match d {
                        InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Invoke { .. } => {
                            for e in 0..num_edges(f, i) {
                                let bc = edge(f, i, e);
                                for (k, &a) in f.list(bc.args).iter().enumerate() {
                                    let t = taint[f.resolve(a).index()];
                                    let pv = f.block_params(bc.block)[k];
                                    if t & !taint[pv.index()] != 0 {
                                        taint[pv.index()] |= t;
                                        changed = true;
                                    }
                                }
                            }
                        }
                        // The result says nothing about where the pointer points.
                        InstData::Icmp { .. } | InstData::Fcmp { .. } => {}
                        // Results of memory reads and calls: a captured
                        // pointer is accounted for where it is captured.
                        InstData::Load { .. }
                        | InstData::AtomicLoad { .. }
                        | InstData::AtomicRmw { .. }
                        | InstData::AtomicCas { .. }
                        | InstData::Call { .. }
                        | InstData::CallIndirect { .. } => {}
                        _ => {
                            if f.num_results(i) == 0 {
                                continue;
                            }
                            let mut t = 0;
                            f.for_each_arg(i, |v| t |= taint[f.resolve(v).index()]);
                            if t != 0 {
                                for r in f.inst_results(i) {
                                    if t & !taint[r.index()] != 0 {
                                        taint[r.index()] |= t;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
            rounds += 1;
            if rounds > 32 {
                return Some(Summary::default());
            }
        }
    }
    let t = |v: Value| taint[f.resolve(v).index()];
    // Self-recursion: assume the best and shrink until stable.
    let mut assume = Summary { no_write: true, ret_fresh: false, nocapture: ptrs, readonly: ptrs };
    let recursive = f.layout_insts().any(|(_, i)| matches!(*f.inst(i), InstData::Call { callee, .. } if callee == me));
    for _ in 0..(2 * MAX_ARGS + 2) {
        let s = effects(f, me, decls, lookup, &t, assume);
        let s = Summary { no_write: s.no_write && assume.no_write, ret_fresh: false, nocapture: s.nocapture & assume.nocapture, readonly: s.readonly & assume.readonly };
        if !recursive || s == assume {
            return Some(s);
        }
        assume = s;
    }
    Some(Summary::default())
}

/// One evaluation of the body with `me_sum` assumed for self calls.
fn effects(
    f: &Function,
    me: FuncId,
    decls: &ModuleDecls,
    lookup: &dyn Fn(FuncId) -> Option<Summary>,
    t: &dyn Fn(Value) -> u32,
    me_sum: Summary,
) -> Summary {
    let entry = f.entry_block().unwrap();
    let mut ptrs = 0u32;
    for (k, &p) in f.block_params(entry).iter().enumerate().take(MAX_ARGS) {
        if f.value_type(p) == Type::PTR {
            ptrs |= 1 << k;
        }
    }
    let mut captured = 0u32;
    let mut written = 0u32;
    let mut writes = false;
    let own_slot = |addr: Value| matches!(decompose(f, addr, 0).0, Base::Slot(_));
    for (_, i) in f.layout_insts() {
        match *f.inst(i) {
            InstData::Load { .. } => {}
            InstData::Store { value, addr, .. } => {
                captured |= t(value);
                written |= t(addr);
                writes |= !own_slot(addr);
            }
            InstData::MemOp { kind, args: [dst, src, len] } => {
                written |= t(dst);
                captured |= t(len);
                if kind == MemOpKind::Set {
                    captured |= t(src);
                }
                writes |= !own_slot(dst);
            }
            InstData::AtomicLoad { .. } | InstData::Fence { .. } => writes = true,
            InstData::AtomicStore { value, addr, .. } | InstData::AtomicRmw { value, addr, .. } => {
                captured |= t(value);
                written |= t(addr);
                writes = true;
            }
            InstData::AtomicCas { addr, expected, replacement, .. } => {
                captured |= t(expected) | t(replacement);
                written |= t(addr);
                writes = true;
            }
            InstData::Call { callee, args } => {
                // Nothing of this function runs after a call that neither
                // returns nor unwinds (with unwinding, the caller's cleanup
                // code runs after a panicking callee wrote or kept pointers).
                if ignores_noreturn_call(decls, callee) {
                    continue;
                }
                let s = if callee == me { Some(me_sum) } else { lookup(callee) };
                match s {
                    Some(s) => {
                        writes |= !s.no_write;
                        for (j, &a) in f.list(args).iter().enumerate() {
                            let ta = t(a);
                            if ta == 0 {
                                continue;
                            }
                            if !s.arg_nocapture(j) {
                                captured |= ta;
                            }
                            if !s.arg_readonly(j) {
                                written |= ta;
                            }
                        }
                    }
                    None => {
                        writes = true;
                        for &a in f.list(args) {
                            captured |= t(a);
                        }
                    }
                }
            }
            InstData::CallIndirect { sig, callee, args } => {
                writes = true;
                captured |= t(callee);
                let abi = abi_nocapture(&f.sigs[sig.index()]);
                for (j, &a) in f.list(args).iter().enumerate() {
                    if j < MAX_ARGS && abi >> j & 1 != 0 {
                        written |= t(a);
                    } else {
                        captured |= t(a);
                    }
                }
            }
            InstData::Return { args } => {
                for &a in f.list(args) {
                    captured |= t(a);
                }
            }
            InstData::Switch { arg, .. } => captured |= t(arg),
            // Pure computations carry the taint to their results; a branch
            // on a pointer (null test) keeps nothing.
            _ => {}
        }
    }
    let nocapture = ptrs & !captured;
    Summary { no_write: !writes, ret_fresh: false, nocapture, readonly: nocapture & !written }
}

/// Summaries of a whole module at once, cycles included: every function
/// starts with the best summary and loses what its body (given the current
/// summaries of its callees) does not support, until nothing changes — the
/// greatest fixpoint. It is sound because each property fails at one
/// instruction of one body (a store, a kept pointer), which the summary of
/// that body reports whatever is assumed of its callees, and the callers'
/// summaries follow.
///
/// Returns `None` if the work limit is hit (the caller keeps what it has).
pub fn solve_module(bodies: &[Option<Function>], decls: &ModuleDecls) -> Option<Summaries> {
    let n = decls.funcs.len();
    let all = (1u32 << MAX_ARGS) - 1;
    let top = Summary { no_write: true, ret_fresh: false, nocapture: all, readonly: all };
    let abi: Vec<u32> = decls.funcs.iter().map(|d| abi_nocapture(&d.sig)).collect();
    let abi_only = |i: usize| (abi[i] != 0).then_some(Summary { no_write: false, ret_fresh: false, nocapture: abi[i], readonly: 0 });
    let mut cur: Vec<Option<Summary>> =
        (0..n).map(|i| if bodies.get(i).is_some_and(|b| b.is_some()) { Some(top) } else { well_known(&decls.funcs[i]).or(abi_only(i)) }).collect();
    let mut callers: Vec<Vec<u32>> = vec![Vec::new(); n];
    let mut callees: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (i, b) in bodies.iter().enumerate() {
        let Some(b) = b else { continue };
        for (_, inst) in b.layout_insts() {
            if let InstData::Call { callee, .. } = *b.inst(inst) {
                let g = callee.index();
                if g != i && bodies.get(g).is_some_and(|x| x.is_some()) && !callees[i].contains(&(g as u32)) {
                    callees[i].push(g as u32);
                    callers[g].push(i as u32);
                }
            }
        }
    }
    // Callees first (DFS post-order), so that most functions are final
    // after one visit.
    let mut order: Vec<u32> = Vec::with_capacity(n);
    let mut state = vec![0u8; n];
    let mut stack: Vec<(u32, usize)> = Vec::new();
    for root in 0..n {
        if state[root] != 0 || bodies[root].is_none() {
            continue;
        }
        state[root] = 1;
        stack.push((root as u32, 0));
        while let Some(&mut (v, ref mut k)) = stack.last_mut() {
            if let Some(&w) = callees[v as usize].get(*k) {
                *k += 1;
                if state[w as usize] == 0 {
                    state[w as usize] = 1;
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
                stack.pop();
            }
        }
    }
    let mut queued = BitSet::new(n);
    let mut queue: std::collections::VecDeque<u32> = order.into_iter().collect();
    for &f in &queue {
        queued.insert(f as usize);
    }
    let mut budget = 16 * queue.len() + 1024;
    while let Some(fi) = queue.pop_front() {
        let fi = fi as usize;
        queued.remove(fi);
        if budget == 0 {
            return None;
        }
        budget -= 1;
        let body = bodies[fi].as_ref().unwrap();
        let old = cur[fi];
        let new = match (summarize(body, FuncId::new(fi), decls, &|g| cur.get(g.index()).copied().flatten()), old) {
            (Some(s), Some(o)) => Some(Summary {
                no_write: s.no_write && o.no_write,
                ret_fresh: false,
                nocapture: (s.nocapture & o.nocapture) | abi[fi],
                readonly: s.readonly & o.readonly,
            }),
            _ => abi_only(fi),
        };
        if new != old {
            cur[fi] = new;
            for &c in &callers[fi] {
                if queued.insert(c as usize) {
                    queue.push_back(c);
                }
            }
        }
    }
    let nounwind = solve_nounwind(bodies, decls).into_iter().map(std::sync::atomic::AtomicBool::new).collect();
    let out = Summaries { v: (0..n).map(|_| AtomicU64::new(0)).collect(), abi, nounwind };
    for (i, s) in cur.iter().enumerate() {
        if let Some(s) = s {
            out.set(FuncId::new(i), *s);
        }
    }
    Some(out)
}
