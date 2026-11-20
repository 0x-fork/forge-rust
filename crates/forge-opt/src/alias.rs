//! Simple, fast alias analysis.
//!
//! An address is decomposed into `base + constant offset` by following
//! `iadd`/`isub` with constants and the offsets of `stack_addr` /
//! `symbol_addr`. Rules:
//! * distinct stack slots never alias; distinct data/function symbols never
//!   alias; a stack slot never aliases a symbol or TLS object;
//! * a stack slot whose address never escapes (only used as a load/store/
//!   memop address, possibly through constant offsets) aliases nothing but
//!   accesses to the same slot, and is not touched by calls;
//! * the same base with non-overlapping constant ranges does not alias;
//! * everything else may alias.

use forge_ir::*;
use smallvec::SmallVec;

use crate::util::iconst_of;

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Base {
    Slot(StackSlot),
    Sym(Symbol),
    Tls(DataId),
    Val(Value),
    /// Address chain too long to analyze: may alias anything.
    Unknown,
}

/// A memory range: `base + off .. base + off + size` (`size == u64::MAX`
/// means unknown).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Loc {
    pub base: Base,
    pub off: i64,
    pub size: u64,
}

impl Loc {
    pub fn overlaps(&self, o: &Loc) -> bool {
        if self.size == u64::MAX || o.size == u64::MAX {
            return true;
        }
        // decompose accumulates offsets modulo the pointer width. A byte
        // after i64::MAX therefore has offset i64::MIN from the same base.
        self.size != 0 && o.size != 0
            && ((o.off.wrapping_sub(self.off) as u64) < self.size
                || (self.off.wrapping_sub(o.off) as u64) < o.size)
    }
    /// True if `self` fully contains `o`.
    pub fn covers(&self, o: &Loc) -> bool {
        self.base == o.base
            && self.size != u64::MAX
            && o.size != u64::MAX
            && self.off <= o.off
            && o.off as i128 + o.size as i128 <= self.off as i128 + self.size as i128
    }
}

/// Decomposes `addr + off` into a base and a constant offset.
pub fn decompose(f: &Function, addr: Value, off: i64) -> (Base, i64) {
    let mut v = f.resolve(addr);
    let mut off = off;
    for step in 0..=64 {
        if step == 64 {
            return (Base::Unknown, 0);
        }
        match f.value_inst_data(v) {
            Some(&InstData::StackAddr { slot, offset }) => return (Base::Slot(slot), off.wrapping_add(i64::from(offset))),
            Some(&InstData::SymbolAddr { sym, offset }) => return (Base::Sym(sym), off.wrapping_add(i64::from(offset))),
            Some(&InstData::TlsAddr { data }) => return (Base::Tls(data), off),
            Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) => v = f.resolve(arg),
            Some(&InstData::Binary { op: BinaryOp::Iadd, args: [x, y] }) => {
                if let Some((_, k)) = iconst_of(f, y) {
                    off = off.wrapping_add(k as u64 as i64);
                    v = f.resolve(x);
                } else if let Some((_, k)) = iconst_of(f, x) {
                    off = off.wrapping_add(k as u64 as i64);
                    v = f.resolve(y);
                } else {
                    break;
                }
            }
            Some(&InstData::Binary { op: BinaryOp::Isub, args: [x, y] }) => {
                if let Some((_, k)) = iconst_of(f, y) {
                    off = off.wrapping_sub(k as u64 as i64);
                    v = f.resolve(x);
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    (Base::Val(v), off)
}

pub fn loc(f: &Function, addr: Value, off: i64, size: u64) -> Loc {
    let (base, off) = decompose(f, addr, off);
    Loc { base, off, size }
}

/// Lower-bound address facts: per value, a root it is computed from by
/// `nonnull`, constant offsets and non-negative offsets (`exact` when only
/// constants), so that the value is at least `root + off`; and per loop
/// param, a root it never goes below (an induction pointer that starts at
/// `root + lo` and only moves up).
#[derive(Default, PartialEq)]
struct LowerBounds {
    walk: Vec<(Value, i64, bool)>,
    iv: rustc_hash::FxHashMap<Value, (Value, i64)>,
}

/// Lower bounds of addresses (see [`LowerBounds`]). A non-negative offset
/// is a "small" integer (a constant below 2^32, a zero-extended 32-bit
/// value, or a counter that only grows by constants up to 2^16 or by
/// zero-extended 16-bit values), possibly scaled by a constant up to 128:
/// such a counter cannot reach 2^56 in any real run, so the scaled offset
/// never wraps (and a valid address does not wrap around the address
/// space).
fn lower_bounds(f: &Function, rpo: &[Block]) -> LowerBounds {
    let Some(entry) = f.entry_block() else { return LowerBounds::default() };
    if !rpo.iter().any(|&b| b != entry && !f.block_params(b).is_empty()) {
        return LowerBounds::default();
    }
    let n = f.values.len();
    // Incoming edge arguments per block param; params of blocks whose
    // edges do not map one argument per param are left out.
    let mut incoming: rustc_hash::FxHashMap<Value, SmallVec<[Value; 2]>> = rustc_hash::FxHashMap::default();
    let mut bad: rustc_hash::FxHashSet<Block> = rustc_hash::FxHashSet::default();
    for &b in rpo {
        let Some(t) = f.terminator(b) else { continue };
        for e in 0..crate::util::num_edges(f, t) {
            let bc = crate::util::edge(f, t, e);
            let ps = f.block_params(bc.block);
            let args = f.list(bc.args);
            if args.len() != ps.len() || matches!(f.inst(t), InstData::Invoke { .. }) {
                bad.insert(bc.block);
                continue;
            }
            for (&p, &a) in ps.iter().zip(args) {
                incoming.entry(p).or_default().push(f.resolve(a));
            }
        }
    }
    incoming.retain(|p, _| matches!(f.value_def(*p), ValueDef::Param(b, _) if b != entry && !bad.contains(&b)));
    if incoming.is_empty() {
        return LowerBounds::default();
    }
    let tiny = |v: Value| match f.value_inst_data(v) {
        Some(&InstData::Unary { op: UnaryOp::Uext, arg, .. }) => f.value_type(arg).bits() <= 16,
        _ => iconst_of(f, v).is_some_and(|(_, k)| k <= 1 << 16),
    };
    // Which values are small: only a sum of two non-constants asks, and
    // most functions have none, so the fixpoint runs when the first one
    // does.
    let compute_small = || -> Vec<bool> {
        let mut small = vec![false; n];
        let inst_small = |small: &[bool], i: Inst| -> bool {
            match *f.inst(i) {
                InstData::Unary { op: UnaryOp::Uext, arg, .. } => f.value_type(arg).bits() <= 32,
                InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                    let (x, y) = (f.resolve(x), f.resolve(y));
                    (small[x.index()] && tiny(y)) || (tiny(x) && small[y.index()])
                }
                _ => iconst_of(f, f.first_result(i)).is_some_and(|(_, k)| k < 1 << 32),
            }
        };
        // Only an addition depends on other values (hence on the params): the
        // first walk computes every instruction and lists the additions, in
        // order, for the walks after it.
        let mut adds: Vec<Inst> = Vec::new();
        let mut first = true;
        let mut recompute = |small: &mut Vec<bool>| {
            if !first {
                for &i in &adds {
                    let r = f.first_result(i);
                    small[r.index()] = inst_small(small, i);
                }
                return;
            }
            first = false;
            for &b in rpo {
                for &i in f.block_insts(b) {
                    if f.num_results(i) == 1 {
                        let r = f.first_result(i);
                        small[r.index()] = inst_small(small, i);
                        if matches!(*f.inst(i), InstData::Binary { op: BinaryOp::Iadd, .. }) {
                            adds.push(i);
                        }
                    }
                }
            }
        };
        // Optimistic fixpoint: params start small and only lose it.
        for p in incoming.keys() {
            small[p.index()] = f.value_type(*p).is_int();
        }
        let mut converged = false;
        for _ in 0..16 {
            recompute(&mut small);
            let mut changed = false;
            for (p, args) in &incoming {
                if small[p.index()] && !args.iter().all(|a| small[a.index()]) {
                    small[p.index()] = false;
                    changed = true;
                }
            }
            if !changed {
                converged = true;
                break;
            }
        }
        if !converged {
            for p in incoming.keys() {
                small[p.index()] = false;
            }
            recompute(&mut small);
        }
        small
    };
    let mut small: Option<Vec<bool>> = None;
    let nonneg = |small: &[bool], v: Value| -> bool {
        if small[v.index()] {
            return true;
        }
        match f.value_inst_data(v) {
            Some(&InstData::Binary { op: BinaryOp::Ishl, args: [x, c] }) => small[f.resolve(x).index()] && iconst_of(f, c).is_some_and(|(_, k)| k <= 7),
            Some(&InstData::Binary { op: BinaryOp::Imul, args: [x, y] }) => {
                let (x, y) = (f.resolve(x), f.resolve(y));
                (small[x.index()] && iconst_of(f, y).is_some_and(|(_, k)| k <= 128)) || (small[y.index()] && iconst_of(f, x).is_some_and(|(_, k)| k <= 128))
            }
            _ => false,
        }
    };
    let mut walk = vec![(Value::INVALID, 0i64, true); n];
    let mut defb = vec![Block::INVALID; n];
    let get = |walk: &[(Value, i64, bool)], v: Value| -> (Value, i64, bool) {
        let w = walk[v.index()];
        if w.0.is_valid() { w } else { (v, 0, true) }
    };
    for &b in rpo {
        for &p in f.block_params(b) {
            defb[p.index()] = b;
        }
        for &i in f.block_insts(b) {
            if f.num_results(i) != 1 {
                continue;
            }
            let r = f.first_result(i);
            defb[r.index()] = b;
            if f.value_type(r) != Type::I64 {
                continue;
            }
            let off = |w: (Value, i64, bool), k: Option<i64>| match k {
                Some(o) => (w.0, o, w.2),
                None => (r, 0, true),
            };
            let w = match *f.inst(i) {
                InstData::Unary { op: UnaryOp::NonNull, arg, .. } => get(&walk, f.resolve(arg)),
                InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                    let (x, y) = (f.resolve(x), f.resolve(y));
                    if let Some((_, k)) = iconst_of(f, y) {
                        let w = get(&walk, x);
                        off(w, w.1.checked_add(k as u64 as i64))
                    } else if let Some((_, k)) = iconst_of(f, x) {
                        let w = get(&walk, y);
                        off(w, w.1.checked_add(k as u64 as i64))
                    } else {
                        let small = small.get_or_insert_with(&compute_small);
                        if nonneg(small, y) {
                            let w = get(&walk, x);
                            (w.0, w.1, false)
                        } else if nonneg(small, x) {
                            let w = get(&walk, y);
                            (w.0, w.1, false)
                        } else {
                            (r, 0, true)
                        }
                    }
                }
                InstData::Binary { op: BinaryOp::Isub, args: [x, y] } => match iconst_of(f, y) {
                    Some((_, k)) => {
                        let w = get(&walk, f.resolve(x));
                        off(w, w.1.checked_sub(k as u64 as i64))
                    }
                    None => (r, 0, true),
                },
                _ => (r, 0, true),
            };
            walk[r.index()] = w;
        }
    }
    // Induction pointers: every incoming value is the param itself plus a
    // non-negative amount, or at least one common root (defined in a block
    // that strictly dominates the param's) plus a constant, possibly
    // through a sibling param already known to be such a pointer (rounds,
    // so that only established facts are used).
    let mut iv: rustc_hash::FxHashMap<Value, (Value, i64)> = rustc_hash::FxHashMap::default();
    let mut ana = None;
    for _ in 0..3 {
        let mut added = false;
        for (&p, args) in &incoming {
            if iv.contains_key(&p) {
                continue;
            }
            let mut root = None;
            let mut lo = i64::MAX;
            let mut ok = true;
            for &a in args {
                let (mut r, mut o, _) = get(&walk, a);
                if r == p {
                    ok &= o >= 0;
                    continue;
                }
                // Through a sibling (a param of the same block): a root
                // defined outside stays, so that accesses based on it
                // directly compare exactly.
                if let Some(&(r2, lo2)) = iv.get(&r).filter(|_| defb[r.index()] == defb[p.index()]) {
                    match lo2.checked_add(o) {
                        Some(x) => (r, o) = (r2, x),
                        None => ok = false,
                    }
                }
                if root.is_some_and(|x| x != r) {
                    ok = false;
                }
                if !ok {
                    break;
                }
                root = Some(r);
                lo = lo.min(o);
            }
            let Some(root) = root else { continue };
            if !ok {
                continue;
            }
            let (pb, rb) = (defb[p.index()], defb[root.index()]);
            if !pb.is_valid() || !rb.is_valid() || rb == pb {
                continue;
            }
            let a = ana.get_or_insert_with(|| crate::util::analyses_dom(f));
            if a.dt().dominates(rb, pb) {
                iv.insert(p, (root, lo));
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    LowerBounds { walk, iv }
}

const ROOT_NONE: u32 = u32::MAX; // not computed / not derived
const ROOT_MIXED: u32 = u32::MAX - 1; // several roots, or a root and something else

/// For each value: the `noalias` entry param it is derived from by pointer
/// arithmetic (`nonnull`, `iadd`/`isub` with a non-pointer operand,
/// `select` and block params agreeing on one root), as a param index.
fn noalias_roots(f: &Function, rpo: &[Block]) -> Vec<u32> {
    // (`root_of` reads a missing entry as `ROOT_NONE`.)
    if f.noalias_args.is_empty() {
        return Vec::new();
    }
    let mut root = vec![ROOT_NONE; f.values.len()];
    let Some(entry) = f.entry_block() else { return root };
    let params = f.block_params(entry);
    for &i in &f.noalias_args {
        if let Some(&p) = params.get(i as usize) {
            root[p.index()] = i;
        }
    }
    // A value is "plain" (no root) unless it is computed from a root; plain
    // values never change, so only rooted ones need the fixpoint.
    let join = |a: u32, b: u32| if a == ROOT_NONE { b } else if b == ROOT_NONE || a == b { a } else { ROOT_MIXED };
    // Whether some edge carries to a param that has a root (the recheck
    // below has nothing to do otherwise).
    let mut rooted = false;
    for _ in 0..8 {
        let mut changed = false;
        // A round in which no block param changed is the last one that
        // changes anything: every instruction saw the roots its operands
        // have now (they are computed before it in this order), and every
        // edge the arguments it carries now.
        let mut param_changed = false;
        for &b in rpo {
            for &i in f.block_insts(b) {
                let r = match *f.inst(i) {
                    InstData::Unary { op: UnaryOp::NonNull, arg, .. } => root[f.resolve(arg).index()],
                    InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } => {
                        let (rx, ry) = (root[f.resolve(x).index()], root[f.resolve(y).index()]);
                        match (rx, ry) {
                            (ROOT_NONE, r) | (r, ROOT_NONE) => r,
                            _ => ROOT_MIXED,
                        }
                    }
                    InstData::Binary { op: BinaryOp::Isub, args: [x, y] } if root[f.resolve(y).index()] == ROOT_NONE => root[f.resolve(x).index()],
                    InstData::Select { args: [x, y], .. } => {
                        let (rx, ry) = (root[f.resolve(x).index()], root[f.resolve(y).index()]);
                        if rx == ROOT_NONE || ry == ROOT_NONE { if rx == ry { ROOT_NONE } else { ROOT_MIXED } } else { join(rx, ry) }
                    }
                    _ => continue,
                };
                let v = f.first_result(i);
                if r != root[v.index()] && root[v.index()] != ROOT_MIXED {
                    root[v.index()] = if root[v.index()] == ROOT_NONE { r } else { join(root[v.index()], r) };
                    changed = true;
                }
            }
            // Block params: all incoming arguments must agree.
            if let Some(t) = f.terminator(b) {
                for e in 0..crate::util::num_edges(f, t) {
                    let bc = crate::util::edge(f, t, e);
                    for (k, &a) in f.list(bc.args).iter().enumerate() {
                        let pv = f.block_params(bc.block)[k];
                        let ra = root[f.resolve(a).index()];
                        let cur = root[pv.index()];
                        rooted |= (cur & ra) != ROOT_NONE;
                        if cur == ROOT_MIXED || ra == cur {
                            continue;
                        }
                        root[pv.index()] = if cur == ROOT_NONE { ra } else { ROOT_MIXED };
                        changed = true;
                        param_changed = true;
                    }
                }
            }
        }
        if !changed || !param_changed {
            break;
        }
    }
    if !rooted {
        return root;
    }
    // A param that some edge feeds with a plain value is not rooted: the
    // join above treats "plain" as "unknown yet"; recheck every edge.
    for &b in rpo {
        if let Some(t) = f.terminator(b) {
            for e in 0..crate::util::num_edges(f, t) {
                let bc = crate::util::edge(f, t, e);
                for (k, &a) in f.list(bc.args).iter().enumerate() {
                    let pv = f.block_params(bc.block)[k];
                    if root[pv.index()] != ROOT_NONE && root[f.resolve(a).index()] == ROOT_NONE {
                        root[pv.index()] = ROOT_MIXED;
                    }
                }
            }
        }
    }
    root
}

/// What the `noalias` entry params (the first 32 of `f.noalias_args`, one
/// bit each) flow into.
///
/// Returns, per value, the params it may be computed from (any instruction
/// but a memory read, a call or a compare carries its operands over), and
/// the params this function may keep a copy of: a value computed from one is
/// stored, or handed to a call that may keep it. A param that is not kept
/// is only ever named by the values that carry its bit, so an address
/// without the bit is not based on it: by `noalias`, the two do not reach
/// the same memory while one of them writes it.
fn noalias_taint(f: &Function, rpo: &[Block], cx: Option<&crate::PassCtx>) -> (Vec<u32>, u32) {
    let Some(&entry) = rpo.first() else { return (Vec::new(), u32::MAX) };
    let params = f.block_params(entry);
    let mut taint = vec![0u32; f.values.len()];
    let mut active = 0u32;
    for (k, &i) in f.noalias_args.iter().enumerate().take(32) {
        if let Some(&p) = params.get(i as usize) {
            taint[p.index()] |= 1 << k;
            active |= 1 << k;
        }
    }
    if active == 0 {
        return (Vec::new(), u32::MAX);
    }
    let mut seen = vec![false; f.blocks.len()];
    let mut captured = 0u32;
    for round in 0.. {
        if round == 8 {
            return (Vec::new(), u32::MAX);
        }
        let mut again = false;
        captured = 0;
        seen.iter_mut().for_each(|s| *s = false);
        for &b in rpo {
            seen[b.index()] = true;
            for &i in f.block_insts(b) {
                let t = |v: Value| taint[f.resolve(v).index()];
                match *f.inst(i) {
                    InstData::Load { .. } | InstData::AtomicLoad { .. } | InstData::Icmp { .. } | InstData::Fcmp { .. } => {}
                    InstData::Store { value, .. } | InstData::AtomicStore { value, .. } | InstData::AtomicRmw { value, .. } => captured |= t(value),
                    InstData::AtomicCas { expected, replacement, .. } => captured |= t(expected) | t(replacement),
                    InstData::MemOp { kind, args: [_, src, len] } => {
                        captured |= t(len);
                        if kind == MemOpKind::Set {
                            captured |= t(src);
                        }
                    }
                    InstData::Call { callee, args } => {
                        // Nothing of this function runs after a call that
                        // does not return.
                        let noreturn = cx.is_some_and(|c| c.decls.func(callee).noreturn);
                        if !noreturn {
                            let s = cx.and_then(|c| crate::fnattr::summary_of(c, callee));
                            for (j, &a) in f.list(args).iter().enumerate() {
                                if !s.is_some_and(|s| s.arg_nocapture(j)) {
                                    captured |= t(a);
                                }
                            }
                        }
                    }
                    InstData::CallIndirect { sig, callee, args } => {
                        let abi = crate::fnattr::abi_nocapture(&f.sigs[sig.index()]);
                        captured |= t(callee);
                        for (j, &a) in f.list(args).iter().enumerate() {
                            if j >= crate::fnattr::MAX_ARGS || abi >> j & 1 == 0 {
                                captured |= t(a);
                            }
                        }
                    }
                    InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Invoke { .. } => {
                        for e in 0..crate::util::num_edges(f, i) {
                            let bc = crate::util::edge(f, i, e);
                            let ps = f.block_params(bc.block);
                            for (k, &a) in f.list(bc.args).iter().enumerate() {
                                let ta = taint[f.resolve(a).index()];
                                let Some(&pv) = ps.get(k) else { continue };
                                if ta & !taint[pv.index()] != 0 {
                                    taint[pv.index()] |= ta;
                                    // The uses of the param were already
                                    // looked at: once more.
                                    again |= seen[bc.block.index()];
                                }
                            }
                        }
                    }
                    _ => {
                        if f.num_results(i) == 0 {
                            // Any other consumer (a return aside: nothing
                            // runs after it) is taken to keep the value.
                            if !matches!(*f.inst(i), InstData::Return { .. }) {
                                f.for_each_arg(i, |v| captured |= taint[f.resolve(v).index()]);
                            }
                            continue;
                        }
                        let mut ta = 0;
                        f.for_each_arg(i, |v| ta |= taint[f.resolve(v).index()]);
                        if ta != 0 {
                            for r in f.inst_results(i) {
                                taint[r.index()] |= ta;
                            }
                        }
                    }
                }
            }
        }
        // Only an uncaptured parameter's bit is queried. Taint grows
        // monotonically, so later rounds cannot make one private again.
        if captured == active {
            return (Vec::new(), u32::MAX);
        }
        if !again {
            break;
        }
    }
    (taint, captured)
}

struct SlotFacts {
    escaped: BitSet,
    captured: BitSet,
    slot_of: Vec<StackSlot>,
    fresh: Vec<(Value, u32, Block)>,
}

/// The first walk of [`AliasInfo::compute_with_order_cx`]: the slots whose
/// address escapes, those of them that may be kept, the slot each value
/// points into, and the results of allocation calls (with their definition
/// number and block, unsorted). The escaped slots and the slot of a value
/// are the same with and without function attributes (`cx`).
fn slot_facts(f: &Function, rpo: &[Block], cx: Option<&crate::PassCtx>) -> SlotFacts {
    let mut escaped = BitSet::new(f.slots.len());
    let mut captured = BitSet::new(f.slots.len());
    let mut fresh: Vec<(Value, u32, Block)> = Vec::new();
    // Definition number of the instruction at hand: one per block, then
    // one per instruction (the same count as for `seq` below).
    let mut n = 0u32;
    let mut slot_of = vec![StackSlot::INVALID; f.values.len()];
    if f.slots.is_empty() {
        // No operand can derive from a stack slot. Allocation results still
        // need their original definition numbers for fresh_apart.
        if let Some(cx) = cx {
            for &b in rpo {
                n += 1;
                for &i in f.block_insts(b) {
                    n += 1;
                    if let InstData::Call { callee, .. } = *f.inst(i)
                        && f.num_results(i) == 1
                        && crate::fnattr::summary_of(cx, callee).is_some_and(|s| s.ret_fresh)
                    {
                        fresh.push((f.first_result(i), n, b));
                    }
                }
            }
        }
        return SlotFacts { escaped, captured, slot_of, fresh };
    }
    let derived = |slot_of: &[StackSlot], v: Value| -> Option<StackSlot> {
        let s = slot_of[f.resolve(v).index()];
        s.is_valid().then_some(s)
    };
    for &b in rpo {
        n += 1;
        for &i in f.block_insts(b) {
            n += 1;
            let mut esc = |slot_of: &[StackSlot], v: Value| {
                if let Some(s) = derived(slot_of, v) {
                    escaped.insert(s.index());
                    captured.insert(s.index());
                }
            };
            match *f.inst(i) {
                InstData::Call { callee, args } if cx.is_some() => {
                    let cx = cx.unwrap();
                    // Nothing of this function runs after a call that
                    // does not return: it keeps no pointer that matters.
                    // (Unless it unwinds: the cleanup code then runs.)
                    let noreturn = crate::fnattr::ignores_noreturn_call(cx.decls, callee);
                    let s = crate::fnattr::summary_of(cx, callee);
                    if s.is_some_and(|s| s.ret_fresh) && f.num_results(i) == 1 {
                        fresh.push((f.first_result(i), n, b));
                    }
                    for (j, &a) in f.list(args).iter().enumerate() {
                        if let Some(sl) = derived(&slot_of, a) {
                            escaped.insert(sl.index());
                            if !noreturn && !s.is_some_and(|s| s.arg_nocapture(j)) {
                                captured.insert(sl.index());
                            }
                        }
                    }
                }
                InstData::StackAddr { slot, .. } => slot_of[f.first_result(i).index()] = slot,
                InstData::Binary { op: BinaryOp::Iadd | BinaryOp::Isub, args: [x, y] } => {
                    match (derived(&slot_of, x), derived(&slot_of, y)) {
                        (Some(s), None) if iconst_of(f, y).is_some() => slot_of[f.first_result(i).index()] = s,
                        (None, Some(s)) if matches!(f.inst(i), InstData::Binary { op: BinaryOp::Iadd, .. }) && iconst_of(f, x).is_some() => {
                            slot_of[f.first_result(i).index()] = s
                        }
                        (sx, sy) => {
                            for s in sx.into_iter().chain(sy) {
                                escaped.insert(s.index());
                                captured.insert(s.index());
                            }
                        }
                    }
                }
                InstData::CallIndirect { sig, callee, args } if cx.is_some() => {
                    // The ABI alone says what the return slot and
                    // by-reference values are used for.
                    let abi = crate::fnattr::abi_nocapture(&f.sigs[sig.index()]);
                    esc(&slot_of, callee);
                    for (j, &a) in f.list(args).iter().enumerate() {
                        if let Some(sl) = derived(&slot_of, a) {
                            escaped.insert(sl.index());
                            if j >= crate::fnattr::MAX_ARGS || abi >> j & 1 == 0 {
                                captured.insert(sl.index());
                            }
                        }
                    }
                }
                InstData::Load { .. } | InstData::AtomicLoad { .. } => {}
                InstData::Store { value, .. } | InstData::AtomicStore { value, .. } => esc(&slot_of, value),
                InstData::AtomicRmw { value, .. } => esc(&slot_of, value),
                InstData::AtomicCas { expected, replacement, .. } => {
                    esc(&slot_of, expected);
                    esc(&slot_of, replacement);
                }
                InstData::MemOp { args, .. } => esc(&slot_of, args[2]),
                _ => f.for_each_arg(i, |v| esc(&slot_of, v)),
            }
        }
    }
    SlotFacts { escaped, captured, slot_of, fresh }
}

/// Per-function alias facts.
#[derive(PartialEq)]
pub struct AliasInfo {
    /// Slots whose address escapes: it is used as something else than the
    /// address of a load/store/memop of this function.
    pub escaped: BitSet,
    /// The escaped slots whose address may be kept somewhere. An escaped
    /// slot that is not captured only had its address passed to `nocapture`
    /// parameters ([`crate::fnattr`]): besides this function's own
    /// loads/stores, only those calls access it, while they run.
    captured: BitSet,
    /// For each value: the slot it points into (if derived from `stack_addr`
    /// through constant offsets).
    pub slot_of: Vec<StackSlot>,
    /// `noalias` param root of each value (see `noalias_roots`).
    root: Vec<u32>,
    /// Per value, the `noalias` params it may be computed from, and the
    /// params the function may keep (see `noalias_taint`); the bit of a
    /// param is its position in `noalias_args`.
    taint: Vec<u32>,
    kept: u32,
    /// Bit of each `noalias` param in `taint`, by param index.
    root_bit: Vec<(u32, u32)>,
    /// Results of allocation calls ([`crate::fnattr::Summary::ret_fresh`]),
    /// sorted, with their definition number and block.
    fresh: Vec<(Value, u32, Block)>,
    /// Per value, when the function allocates: a number that grows along
    /// the walk (0: not seen) and the defining block.
    seq: Vec<(u32, Block)>,
    entry: Block,
    /// Lower-bound address facts, empty when the function has no loop
    /// params (see [`lower_bounds`]).
    lb: LowerBounds,
}

thread_local! {
    /// The facts (with function attributes) of the function the pipeline
    /// is running on this thread, while they hold: `None` unless one of
    /// the [`SHARING`] passes is running as a step of [`crate::run_passes`]
    /// (or has just run and reported no change), `Some(None)` when none
    /// of them has computed the facts since the function last changed.
    static SHARED: std::cell::RefCell<Option<Option<std::rc::Rc<AliasInfo>>>> = const { std::cell::RefCell::new(None) };
}

/// The passes that leave the function as it was when they report no change
/// (as far as the facts can tell: `cse` says when it does not, see
/// [`forget_shared`]), so that the facts one of them computed still hold
/// for the next one ([`AliasInfo::shared`]). They run in a row in the
/// pipelines.
pub(crate) const SHARING: &[&str] = &["cse", "memcpyopt", "dse"];

/// [`crate::run_passes`] says what its next step is, and when a step has
/// changed the function (`false`): the facts are kept from one [`SHARING`]
/// step to the next one only. A pass that another pass runs on its own
/// (`run_pass`) is no such step, and shares nothing.
pub(crate) fn share(on: bool) {
    SHARED.with(|c| {
        let mut c = c.borrow_mut();
        if !on {
            *c = None;
        } else if c.is_none() {
            *c = Some(None);
        }
    });
}

/// Forgets the shared facts: for a [`SHARING`] pass that changes the
/// function in a way it does not report, and that the facts depend on.
pub(crate) fn forget_shared() {
    SHARED.with(|c| {
        if let Some(slot) = &mut *c.borrow_mut() {
            *slot = None;
        }
    });
}

impl AliasInfo {
    /// [`Self::compute_with_order_cx`] with the attributes of `cx`, for one
    /// of the [`SHARING`] passes: the facts the pass before it computed, if
    /// the function has not changed since. `untouched` says that the
    /// calling pass has not changed the function yet either.
    /// (`FORGE_VERIFY_EACH_PASS=1` checks that what is handed out is what a
    /// fresh computation returns.)
    pub fn shared(f: &Function, rpo: &[Block], cx: &crate::PassCtx, untouched: bool) -> std::rc::Rc<AliasInfo> {
        SHARED.with(|c| {
            let mut c = c.borrow_mut();
            if !untouched {
                if let Some(slot) = &mut *c {
                    *slot = None;
                }
                return std::rc::Rc::new(Self::compute_with_order_cx(f, rpo, Some(cx)));
            }
            if let Some(Some(a)) = &*c {
                if crate::options().verify_each {
                    assert!(**a == Self::compute_with_order_cx(f, rpo, Some(cx)), "forge-opt: stale shared alias facts of {}", f.name);
                }
                return a.clone();
            }
            let a = std::rc::Rc::new(Self::compute_with_order_cx(f, rpo, Some(cx)));
            if let Some(slot) = &mut *c {
                *slot = Some(a.clone());
            }
            a
        })
    }

    pub fn compute(f: &Function) -> AliasInfo {
        let ana = crate::util::analyses_rpo(f);
        Self::compute_with_order(f, ana.rpo())
    }

    /// The slots whose address escapes and the slot each value points
    /// into (`escaped` and `slot_of` of [`Self::compute`], with or without
    /// function attributes), for a pass that asks nothing else.
    pub fn slots(f: &Function) -> (BitSet, Vec<StackSlot>) {
        let ana = crate::util::analyses_rpo(f);
        let SlotFacts { escaped, slot_of, .. } = slot_facts(f, ana.rpo(), None);
        (escaped, slot_of)
    }

    /// Reuse the slot subset of a preceding pass's alias facts until the
    /// first mutation. Unlike capture and freshness, these facts do not
    /// depend on callee summaries.
    pub(crate) fn shared_slots(f: &Function, untouched: bool) -> (BitSet, Vec<StackSlot>) {
        if untouched && let Some(facts) = SHARED.with_borrow(|s| s.as_ref().and_then(Clone::clone)) {
            let slots = (facts.escaped.clone(), facts.slot_of.clone());
            if crate::options().verify_each { assert!(slots == Self::slots(f)); }
            return slots;
        }
        Self::slots(f)
    }

    /// [`Self::compute`] with the function attributes of `cx`.
    pub fn compute_cx(f: &Function, cx: &crate::PassCtx) -> AliasInfo {
        let ana = crate::util::analyses_rpo(f);
        Self::compute_with_order_cx(f, ana.rpo(), Some(cx))
    }

    /// `order` must list every reachable block with dominators first (RPO).
    pub fn compute_with_order(f: &Function, rpo: &[Block]) -> AliasInfo {
        Self::compute_with_order_cx(f, rpo, None)
    }

    pub fn compute_with_order_cx(f: &Function, rpo: &[Block], cx: Option<&crate::PassCtx>) -> AliasInfo {
        let cx = cx.filter(|c| c.attrs.is_some());
        let SlotFacts { escaped, captured, slot_of, mut fresh } = slot_facts(f, rpo, cx);
        // Definition numbers, only if they will be asked for.
        let mut seq: Vec<(u32, Block)> = Vec::new();
        if !fresh.is_empty() {
            fresh.sort_unstable_by_key(|x| x.0);
            seq = vec![(0, Block::INVALID); f.values.len()];
            let mut n = 0u32;
            for &b in rpo {
                n += 1;
                for &p in f.block_params(b) {
                    seq[p.index()] = (n, b);
                }
                for &i in f.block_insts(b) {
                    n += 1;
                    for r in f.inst_results(i) {
                        seq[r.index()] = (n, b);
                    }
                }
            }
        }
        let root = noalias_roots(f, rpo);
        let (taint, kept) = if f.noalias_args.is_empty() { (Vec::new(), u32::MAX) } else { noalias_taint(f, rpo, cx) };
        let root_bit = if taint.is_empty() { Vec::new() } else { f.noalias_args.iter().take(32).enumerate().map(|(k, &i)| (i, 1u32 << k)).collect() };
        let lb = lower_bounds(f, rpo);
        AliasInfo { escaped, captured, slot_of, root, taint, kept, root_bit, fresh, seq, entry: rpo.first().copied().unwrap_or(Block::INVALID), lb }
    }

    /// A base that only this function can access (non-escaping slot).
    #[inline]
    pub fn is_local(&self, base: Base) -> bool {
        matches!(base, Base::Slot(s) if !self.escaped.contains(s.index()))
    }

    pub fn may_alias(&self, a: &Loc, b: &Loc) -> bool {
        use Base::*;
        match (a.base, b.base) {
            (Unknown, _) | (_, Unknown) => true,
            (Slot(x), Slot(y)) => x == y && a.overlaps(b),
            (Slot(s), Val(v)) | (Val(v), Slot(s)) => self.captured.contains(s.index()) && self.fresh_of(v).is_none() && self.private_root(v) == 0,
            (Slot(_), _) | (_, Slot(_)) => false,
            (Sym(x), Sym(y)) => x == y && a.overlaps(b),
            (Tls(x), Tls(y)) => x == y && a.overlaps(b),
            (Val(x), Val(y)) => {
                if x != y {
                    // Derived from two different noalias params: disjoint.
                    let (rx, ry) = (self.root_of(x), self.root_of(y));
                    !(rx < ROOT_MIXED && ry < ROOT_MIXED && rx != ry)
                        && !self.fresh_apart(x, y)
                        && !self.fresh_apart(y, x)
                        && !self.root_apart(x, y)
                        && !self.root_apart(y, x)
                        && !self.lb_apart(x, a, y, b)
                } else {
                    a.overlaps(b)
                }
            }
            // A new allocation is no global or thread-local, and neither is
            // what a `noalias` param that is not kept points to.
            (Val(v), _) | (_, Val(v)) => self.fresh_of(v).is_none() && self.private_root(v) == 0,
            _ => true,
        }
    }

    /// `a` (based on `x`) and `b` (based on `y`) are apart by the lower
    /// bounds of [`lower_bounds`]: over a common root, one access is exact
    /// and the other one starts at or past its end.
    fn lb_apart(&self, x: Value, a: &Loc, y: Value, b: &Loc) -> bool {
        if self.lb.walk.is_empty() || a.size == u64::MAX || b.size == u64::MAX {
            return false;
        }
        let cands = |v: Value| -> SmallVec<[(Value, i64, bool); 3]> {
            let mut c: SmallVec<[(Value, i64, bool); 3]> = SmallVec::new();
            c.push((v, 0, true));
            // (Values made after the analysis have no facts.)
            let w = self.lb.walk.get(v.index()).copied().unwrap_or((Value::INVALID, 0, true));
            let (r, o) = if w.0.is_valid() { (w.0, w.1) } else { (v, 0) };
            if r != v {
                c.push(w);
            }
            if let Some(&(root, lo)) = self.lb.iv.get(&r) {
                c.push((root, lo.saturating_add(o), false));
            }
            c
        };
        let (cx, cy) = (cands(x), cands(y));
        for &(rx, ox, ex) in &cx {
            for &(ry, oy, ey) in &cy {
                if rx != ry {
                    continue;
                }
                let a0 = ox as i128 + a.off as i128;
                let b0 = oy as i128 + b.off as i128;
                if (ex && b0 >= a0 + a.size as i128) || (ey && a0 >= b0 + b.size as i128) {
                    return true;
                }
            }
        }
        false
    }

    #[inline]
    fn fresh_of(&self, v: Value) -> Option<(u32, Block)> {
        if self.fresh.is_empty() {
            return None;
        }
        self.fresh.binary_search_by_key(&v, |x| x.0).ok().map(|k| (self.fresh[k].1, self.fresh[k].2))
    }

    /// `x` is the result of an allocation call and `y` cannot point into
    /// that object: `y` is the result of another allocation call, or it was
    /// computed before `x` on every path (in the entry block or earlier in
    /// the same block), when the object did not exist yet. A pointer into
    /// an object the same call made earlier (in a loop) is a pointer into
    /// another object.
    fn fresh_apart(&self, x: Value, y: Value) -> bool {
        let Some((nx, bx)) = self.fresh_of(x) else { return false };
        if self.fresh_of(y).is_some() {
            return true;
        }
        match self.seq.get(y.index()) {
            Some(&(ny, by)) => ny != 0 && ny < nx && (by == self.entry || by == bx),
            None => false,
        }
    }

    /// The bit of the `noalias` param `v` is derived from by pointer
    /// arithmetic, if the function keeps no copy of that param: only
    /// values that carry the bit are based on it. 0 otherwise.
    #[inline]
    fn private_root(&self, v: Value) -> u32 {
        if self.taint.is_empty() {
            return 0;
        }
        let r = self.root_of(v);
        if r >= ROOT_MIXED {
            return 0;
        }
        match self.root_bit.iter().find(|x| x.0 == r) {
            Some(&(_, bit)) if self.kept & bit == 0 => bit,
            _ => 0,
        }
    }

    /// `x` is based on a `noalias` param the function keeps no copy of,
    /// and `y` is not computed from that param.
    #[inline]
    fn root_apart(&self, x: Value, y: Value) -> bool {
        let bit = self.private_root(x);
        bit != 0 && self.taint.get(y.index()).is_some_and(|&t| t & bit == 0)
    }

    #[inline]
    fn root_of(&self, v: Value) -> u32 {
        self.root.get(v.index()).copied().unwrap_or(ROOT_NONE)
    }

    /// Can a call (or other opaque memory effect) touch `l`?
    #[inline]
    pub fn call_may_touch(&self, l: &Loc) -> bool {
        !self.is_local(l.base)
    }

    /// A slot that nothing outside this function holds a pointer to: only
    /// its own accesses and the calls it passes the address to reach it.
    #[inline]
    pub fn is_private(&self, base: Base) -> bool {
        matches!(base, Base::Slot(s) if !self.captured.contains(s.index()))
    }

    /// An escaped slot that is not captured.
    #[inline]
    pub fn is_exposed(&self, base: Base) -> bool {
        matches!(base, Base::Slot(s) if self.escaped.contains(s.index()) && !self.captured.contains(s.index()))
    }

    /// Whether some slot escapes without being captured.
    pub fn has_exposed(&self) -> bool {
        self.escaped.iter().any(|s| !self.captured.contains(s))
    }

    /// Does `call` receive a pointer into slot `s`? With `written`, only
    /// through a parameter the callee may write through.
    fn passes_slot(&self, f: &Function, cx: &crate::PassCtx, call: Inst, s: StackSlot, written: bool) -> bool {
        match *f.inst(call) {
            InstData::Call { callee, args } => {
                let sum = crate::fnattr::summary_of(cx, callee);
                f.list(args).iter().enumerate().any(|(j, &a)| {
                    self.slot_of.get(f.resolve(a).index()) == Some(&s) && !(written && sum.is_some_and(|x| x.arg_readonly(j)))
                })
            }
            InstData::CallIndirect { args, .. } => f.list(args).iter().any(|&a| self.slot_of.get(f.resolve(a).index()) == Some(&s)),
            _ => true,
        }
    }

    /// `v` is based on a `noalias` param the function keeps no copy of,
    /// and `call` is given nothing computed from that param: the callee has
    /// no pointer based on it, so (by `noalias`) it does not touch the
    /// memory this function reaches through `v`.
    fn call_blind_to(&self, f: &Function, call: Inst, v: Value) -> bool {
        let bit = self.private_root(v);
        if bit == 0 {
            return false;
        }
        let mut blind = true;
        f.for_each_arg(call, |a| blind &= self.taint.get(f.resolve(a).index()).is_some_and(|&t| t & bit == 0));
        blind
    }

    /// Can the call instruction `call` write `l`, if it returns?
    pub fn call_may_write(&self, f: &Function, cx: &crate::PassCtx, call: Inst, l: &Loc) -> bool {
        let no_write = || matches!(*f.inst(call), InstData::Call { callee, .. } if crate::fnattr::summary_of(cx, callee).is_some_and(|s| s.no_write));
        match l.base {
            Base::Slot(s) if !self.escaped.contains(s.index()) => false,
            Base::Slot(s) if !self.captured.contains(s.index()) => self.passes_slot(f, cx, call, s, true),
            Base::Val(v) if self.call_blind_to(f, call, v) => false,
            _ => !no_write(),
        }
    }

    /// Can the call instruction `call` read `l`?
    pub fn call_may_read(&self, f: &Function, cx: &crate::PassCtx, call: Inst, l: &Loc) -> bool {
        match l.base {
            Base::Slot(s) if !self.escaped.contains(s.index()) => false,
            Base::Slot(s) if !self.captured.contains(s.index()) => self.passes_slot(f, cx, call, s, false),
            Base::Val(v) => !self.call_blind_to(f, call, v),
            _ => true,
        }
    }
}
