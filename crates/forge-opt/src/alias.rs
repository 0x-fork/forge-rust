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

use forge_ir::analysis::{Cfg, reverse_postorder};
use forge_ir::*;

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
        let (a0, a1) = (self.off as i128, self.off as i128 + self.size as i128);
        let (b0, b1) = (o.off as i128, o.off as i128 + o.size as i128);
        a0 < b1 && b0 < a1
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
            Some(&InstData::StackAddr { slot, offset }) => return (Base::Slot(slot), off + offset as i64),
            Some(&InstData::SymbolAddr { sym, offset }) => return (Base::Sym(sym), off + offset as i64),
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

const ROOT_NONE: u32 = u32::MAX; // not computed / not derived
const ROOT_MIXED: u32 = u32::MAX - 1; // several roots, or a root and something else

/// For each value: the `noalias` entry param it is derived from by pointer
/// arithmetic (`nonnull`, `iadd`/`isub` with a non-pointer operand,
/// `select` and block params agreeing on one root), as a param index.
fn noalias_roots(f: &Function, rpo: &[Block]) -> Vec<u32> {
    let mut root = vec![ROOT_NONE; f.values.len()];
    let Some(entry) = f.entry_block() else { return root };
    if f.noalias_args.is_empty() {
        return root;
    }
    let params = f.block_params(entry);
    for &i in &f.noalias_args {
        if let Some(&p) = params.get(i as usize) {
            root[p.index()] = i;
        }
    }
    // A value is "plain" (no root) unless it is computed from a root; plain
    // values never change, so only rooted ones need the fixpoint.
    let join = |a: u32, b: u32| if a == ROOT_NONE { b } else if b == ROOT_NONE || a == b { a } else { ROOT_MIXED };
    for _ in 0..8 {
        let mut changed = false;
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
                        if cur == ROOT_MIXED || ra == cur {
                            continue;
                        }
                        root[pv.index()] = if cur == ROOT_NONE { ra } else { ROOT_MIXED };
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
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

/// Per-function alias facts.
pub struct AliasInfo {
    /// Slots whose address escapes.
    pub escaped: BitSet,
    /// For each value: the slot it points into (if derived from `stack_addr`
    /// through constant offsets).
    pub slot_of: Vec<StackSlot>,
    /// `noalias` param root of each value (see `noalias_roots`).
    root: Vec<u32>,
}

impl AliasInfo {
    pub fn compute(f: &Function) -> AliasInfo {
        let cfg = Cfg::compute(f);
        let rpo = reverse_postorder(f, &cfg);
        Self::compute_with_order(f, &rpo)
    }

    /// `order` must list every reachable block with dominators first (RPO).
    pub fn compute_with_order(f: &Function, rpo: &[Block]) -> AliasInfo {
        let mut escaped = BitSet::new(f.slots.len());
        let mut slot_of = vec![StackSlot::INVALID; f.values.len()];
        let derived = |slot_of: &[StackSlot], v: Value| -> Option<StackSlot> {
            let s = slot_of[f.resolve(v).index()];
            s.is_valid().then_some(s)
        };
        for &b in rpo {
            for &i in f.block_insts(b) {
                let mut esc = |slot_of: &[StackSlot], v: Value| {
                    if let Some(s) = derived(slot_of, v) {
                        escaped.insert(s.index());
                    }
                };
                match *f.inst(i) {
                    InstData::StackAddr { slot, .. } => slot_of[f.first_result(i).index()] = slot,
                    InstData::Binary { op: BinaryOp::Iadd | BinaryOp::Isub, args: [x, y] } => {
                        let cx = iconst_of(f, x).is_some();
                        let cy = iconst_of(f, y).is_some();
                        match (derived(&slot_of, x), derived(&slot_of, y)) {
                            (Some(s), None) if cy => slot_of[f.first_result(i).index()] = s,
                            (None, Some(s)) if cx && matches!(f.inst(i), InstData::Binary { op: BinaryOp::Iadd, .. }) => {
                                slot_of[f.first_result(i).index()] = s
                            }
                            _ => {
                                esc(&slot_of, x);
                                esc(&slot_of, y);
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
        let root = noalias_roots(f, rpo);
        AliasInfo { escaped, slot_of, root }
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
            (Slot(s), Val(_)) | (Val(_), Slot(s)) => self.escaped.contains(s.index()),
            (Slot(_), _) | (_, Slot(_)) => false,
            (Sym(x), Sym(y)) => x == y && a.overlaps(b),
            (Tls(x), Tls(y)) => x == y && a.overlaps(b),
            (Val(x), Val(y)) => {
                if x != y {
                    // Derived from two different noalias params: disjoint.
                    let (rx, ry) = (self.root_of(x), self.root_of(y));
                    !(rx < ROOT_MIXED && ry < ROOT_MIXED && rx != ry)
                } else {
                    a.overlaps(b)
                }
            }
            _ => true,
        }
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
}
