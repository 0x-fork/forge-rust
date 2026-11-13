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

/// Per-function alias facts.
pub struct AliasInfo {
    /// Slots whose address escapes.
    pub escaped: BitSet,
    /// For each value: the slot it points into (if derived from `stack_addr`
    /// through constant offsets).
    pub slot_of: Vec<StackSlot>,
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
        AliasInfo { escaped, slot_of }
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
            (Val(x), Val(y)) => x != y || a.overlaps(b),
            _ => true,
        }
    }

    /// Can a call (or other opaque memory effect) touch `l`?
    #[inline]
    pub fn call_may_touch(&self, l: &Loc) -> bool {
        !self.is_local(l.base)
    }
}
