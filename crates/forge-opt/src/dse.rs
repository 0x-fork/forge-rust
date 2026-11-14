//! Dead store elimination.
//!
//! * Stores (and memsets/memcpys) into non-escaping stack slots that are
//!   never read anywhere are removed.
//! * Within a block, a store is removed when a later store in the same
//!   block fully overwrites its location with no possible read in between
//!   (calls/atomics read all escaped memory and may not return, so they
//!   block elimination of non-local stores).
//! * Stores into non-escaping slots that are not read before the block
//!   returns or traps are removed.

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::alias::{AliasInfo, Base, Loc, loc};
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    dse(f, cx)
}

pub fn dse(f: &mut Function, cx: &PassCtx) -> bool {
    if f.layout.is_empty() || !f.layout_insts().any(|(_, i)| matches!(f.inst(i), InstData::Store { .. } | InstData::MemOp { .. })) {
        return false;
    }
    let alias = AliasInfo::compute_cx(f, cx);
    let nslots = f.slots.len();
    let local_slot = |l: &Loc| match l.base {
        Base::Slot(s) if !alias.escaped.contains(s.index()) => Some(s),
        _ => None,
    };
    // Slots only this function's accesses and the calls they are passed to
    // can reach (a call that gets the address counts as a read below).
    let private_slot = |l: &Loc| match l.base {
        Base::Slot(s) if alias.is_private(l.base) => Some(s),
        _ => None,
    };
    // Slots that are read somewhere (derived-address tracking has no depth limit).
    let mut read = BitSet::new(nslots);
    let slot_of = |v: Value| {
        let s = alias.slot_of.get(f.resolve(v).index()).copied().unwrap_or(StackSlot::INVALID);
        s.is_valid().then_some(s)
    };
    for (_, i) in f.layout_insts() {
        let a = match *f.inst(i) {
            InstData::Load { addr, .. }
            | InstData::AtomicLoad { addr, .. }
            | InstData::AtomicRmw { addr, .. }
            | InstData::AtomicCas { addr, .. } => Some(addr),
            InstData::MemOp { kind, args: [_, src, _] } if kind != MemOpKind::Set => Some(src),
            _ => None,
        };
        if let Some(s) = a.and_then(slot_of) {
            read.insert(s.index());
        }
    }
    let mut changed = false;
    let mut killed: SmallVec<[Loc; 16]> = SmallVec::new();
    let mut read_after = BitSet::new(nslots);
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        killed.clear();
        read_after.clear();
        let insts = f.block_insts(b);
        let exit_dead = matches!(insts.last().map(|&i| f.inst(i)), Some(InstData::Return { .. } | InstData::Trap { .. }));
        let mut dead: SmallVec<[Inst; 4]> = SmallVec::new();
        let invoking = f.invoking_call(b);
        for &i in insts.iter().rev() {
            if Some(i) == invoking {
                // The unwind edge leaves here: what was stored before the
                // call is what the landing pad sees.
                killed.clear();
            }
            match *f.inst(i) {
                InstData::Store { flags, value, addr, offset } => {
                    let l = loc(f, addr, offset as i64, f.value_type(value).bytes() as u64);
                    if flags.contains(MemFlags::VOLATILE) {
                        continue;
                    }
                    let never_read = local_slot(&l).is_some_and(|s| !read.contains(s.index()));
                    let dead_at_exit = exit_dead && private_slot(&l).is_some_and(|s| !read_after.contains(s.index()));
                    if never_read || dead_at_exit || killed.iter().any(|k| k.covers(&l)) {
                        dead.push(i);
                    } else if l.base != Base::Unknown && killed.len() < 16 {
                        killed.push(l);
                    }
                }
                InstData::Load { ty, addr, offset, .. } => {
                    let l = loc(f, addr, offset as i64, ty.bytes() as u64);
                    killed.retain(|k| !alias.may_alias(k, &l));
                    mark_read(&l, &mut read_after, nslots);
                }
                InstData::MemOp { kind, args: [dst, src, len] } => {
                    // Backward scan: the write (dst) happens after the read (src).
                    let size = iconst_of(f, len).map_or(u64::MAX, |(_, k)| k as u64);
                    let ld = loc(f, dst, 0, size);
                    let never_read = local_slot(&ld).is_some_and(|s| !read.contains(s.index()));
                    let dead_at_exit = exit_dead && private_slot(&ld).is_some_and(|s| !read_after.contains(s.index()));
                    if never_read || dead_at_exit || (size != u64::MAX && killed.iter().any(|k| k.covers(&ld))) {
                        dead.push(i);
                    } else if size != u64::MAX && ld.base != Base::Unknown && killed.len() < 16 {
                        killed.push(ld);
                    }
                    if kind != MemOpKind::Set {
                        let ls = loc(f, src, 0, size);
                        killed.retain(|k| !alias.may_alias(k, &ls));
                        mark_read(&ls, &mut read_after, nslots);
                    }
                }
                InstData::AtomicLoad { addr, ty, .. } => {
                    let l = loc(f, addr, 0, ty.bytes() as u64);
                    mark_read(&l, &mut read_after, nslots);
                    killed.retain(|k| alias.is_local(k.base));
                }
                InstData::AtomicRmw { addr, ty, .. } | InstData::AtomicCas { addr, ty, .. } => {
                    let l = loc(f, addr, 0, ty.bytes() as u64);
                    mark_read(&l, &mut read_after, nslots);
                    killed.retain(|k| alias.is_local(k.base) && !alias.may_alias(k, &l));
                }
                InstData::Call { .. } | InstData::CallIndirect { .. } if cx.attrs.is_some() => {
                    // A store the call cannot read stays overwritten by the
                    // later one (if the call does not return, nothing reads
                    // it at all).
                    // A call that unwinds out of the function leaves the
                    // caller-visible memory to the callers' landing pads.
                    let unwinds = cx.call_may_unwind(f, i);
                    killed.retain(|k| !alias.call_may_read(f, cx, i, k) && (!unwinds || alias.is_local(k.base)));
                    f.for_each_arg(i, |a| {
                        let s = alias.slot_of.get(f.resolve(a).index()).copied().unwrap_or(StackSlot::INVALID);
                        if s.is_valid() {
                            read_after.insert(s.index());
                        }
                    });
                }
                InstData::Call { .. } | InstData::CallIndirect { .. } | InstData::Fence { .. } | InstData::AtomicStore { .. } => {
                    killed.retain(|k| alias.is_local(k.base));
                }
                _ => {}
            }
        }
        if !dead.is_empty() {
            f.blocks[b.index()].insts.retain(|i| !dead.contains(i));
            changed = true;
        }
    }
    changed
}

fn mark_read(l: &Loc, read_after: &mut BitSet, nslots: usize) {
    match l.base {
        Base::Slot(s) => {
            read_after.insert(s.index());
        }
        Base::Unknown => {
            // Could read any slot.
            for i in 0..nslots {
                read_after.insert(i);
            }
        }
        _ => {}
    }
}
