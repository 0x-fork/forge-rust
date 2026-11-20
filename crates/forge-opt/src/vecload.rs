//! Vector loads of 16 bytes that were copied as two words.
//!
//! ```text
//! a = load.i64 p               v = load.v128 p
//! b = load.i64 p+8        =>   (the word copy dies when the slot has no
//! store a, ss                   other reader)
//! store b, ss+8
//! v = load.v128 ss
//! ```
//! An unaligned vector load (`vld1q_u8`, `_mm_loadu_si128`: a
//! `read_unaligned`) can reach the backend as a two-word copy into the
//! vector's slot followed by the load of the slot. Left alone, each load
//! costs two stores and a 16-byte reload the store buffer cannot forward
//! (memchr's memmem prefilter does two per step).
//!
//! The pattern is matched inside one block: the two stores come right
//! before the vector load, and nothing writes memory between the word loads
//! and the stores, so the 16 bytes at `p` are still the ones the words held.
//! Both targets are little-endian: the word at the lower address is the low
//! half.

use forge_ir::*;

use crate::util::*;

/// How far back the word loads are looked for.
const WINDOW: usize = 32;

pub fn run(f: &mut Function) -> bool {
    if !f.values.iter().any(|v| v.ty == Type::V128) {
        return false;
    }
    let mut changed = join_loaded_lanes(f);
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let mut k = 2;
        while k < f.blocks[b.index()].insts.len() {
            if let Some((p, off, flags, at)) = find(f, b, k) {
                let l = f.blocks[b.index()].insts[k];
                let (ni, nv) = make1(f, InstData::Load { ty: Type::V128, flags, addr: p, offset: off }, Type::V128);
                let old = f.first_result(l);
                f.replace_uses(old, nv);
                let insts = &mut f.blocks[b.index()].insts;
                insts.remove(k);
                insts.insert(at, ni);
                changed = true;
            }
            k += 1;
        }
    }
    if changed {
        resolve_aliases(f);
    }
    changed
}

/// Combine words assembled into a vector even when the loads are in a
/// dominating block. Put the wide load at the first word: only events
/// *between* the two reads can make their contents disagree.
fn join_loaded_lanes(f: &mut Function) -> bool {
    let mut matches = Vec::new();
    for (_, i) in f.layout_insts() {
        let InstData::InsertLane { shape: VecShape::I64x2, lane: 1, args: [base, high] } = *f.inst(i) else { continue };
        let Some(&InstData::Splat { shape: VecShape::I64x2, arg: low }) = f.value_inst_data(f.resolve(base)) else { continue };
        if let (Some((a, fa, pa, off)), Some((b, fb, pb, high_off))) = (word_load(f, low), word_load(f, high))
            && pa == pb && off.checked_add(8) == Some(high_off)
        {
            let keep = MemFlags::NOTRAP.0 | MemFlags::READONLY.0 | MemFlags::SCOPED.0 | MemFlags::STACK.0;
            matches.push((i, a, b, pa, off, MemFlags(fa.0 & fb.0 & keep)));
        }
    }
    if matches.is_empty() { return false }
    let mut positions = vec![(Block::INVALID, 0); f.insts.len()];
    for &block in &f.layout {
        for (index, &i) in f.block_insts(block).iter().enumerate() {
            positions[i.index()] = (block, index);
        }
    }
    let mut loads = Vec::new();
    let mut removed = BitSet::new(f.insts.len());
    for (assemble, a, b, addr, offset, flags) in matches {
        let (block, left) = positions[a.index()];
        let (other, right) = positions[b.index()];
        if block != other || left.abs_diff(right) > WINDOW {
            continue;
        }
        let first = left.min(right);
        let between = &f.block_insts(block)[first + 1..left.max(right)];
        if !between.iter().all(|&i| {
            let d = f.inst(i);
            d.is_pure() || matches!(d, InstData::Load { flags, .. }
                if flags.contains(MemFlags::NOTRAP) && !flags.contains(MemFlags::VOLATILE))
        }) {
            continue;
        }
        let (load, result) = make1(f, InstData::Load { ty: Type::V128, flags, addr, offset }, Type::V128);
        loads.push((block, first, load));
        removed.insert(assemble.index());
        f.replace_uses(f.first_result(assemble), result);
    }
    if loads.is_empty() { return false }
    // Insert backwards so that the original positions stay valid.
    loads.sort_unstable_by_key(|&(block, index, _)| (block, std::cmp::Reverse(index)));
    for (block, index, load) in loads {
        f.blocks[block.index()].insts.insert(index, load);
    }
    for &block in &f.layout {
        f.blocks[block.index()].insts.retain(|i| !removed.contains(i.index()));
    }
    resolve_aliases(f);
    true
}

fn word_load(f: &Function, v: Value) -> Option<(Inst, MemFlags, Value, i32)> {
    let i = f.value_inst(f.resolve(v))?;
    match *f.inst(i) {
        InstData::Load { ty: Type::I64, flags, addr, offset } if !flags.contains(MemFlags::VOLATILE) => {
            Some((i, flags, f.resolve(addr), offset))
        }
        _ => None,
    }
}

/// The vector load at position `k` of `b` reads two words just stored:
/// returns the address they were loaded from (base, offset), the flags of
/// the vector load to make and the position to put it at.
fn find(f: &Function, b: Block, k: usize) -> Option<(Value, i32, MemFlags, usize)> {
    let insts = &f.blocks[b.index()].insts;
    let InstData::Load { ty: Type::V128, flags, addr, offset } = *f.inst(insts[k]) else { return None };
    if flags.contains(MemFlags::VOLATILE) {
        return None;
    }
    let addr = f.resolve(addr);
    let mut halves = [None; 2];
    for &s in &insts[k - 2..k] {
        let InstData::Store { flags: sf, value, addr: sa, offset: so } = *f.inst(s) else { return None };
        if sf.contains(MemFlags::VOLATILE) || f.resolve(sa) != addr {
            return None;
        }
        let v = f.resolve(value);
        if f.value_type(v) != Type::I64 {
            return None;
        }
        match so as i64 - offset as i64 {
            0 => halves[0] = Some(v),
            8 => halves[1] = Some(v),
            _ => return None,
        }
    }
    let (Some(lo), Some(hi)) = (halves[0], halves[1]) else { return None };
    let (il, fl, pl, ol) = word_load(f, lo)?;
    let (ih, fh, ph, oh) = word_load(f, hi)?;
    if pl != ph || oh as i64 != ol as i64 + 8 {
        return None;
    }
    // Both words are loaded in this block, and nothing is written between
    // the first of them and the stores.
    let start = (k - 2).saturating_sub(WINDOW);
    let at = k - 2;
    let pos_l = insts[start..at].iter().position(|&x| x == il)?;
    let pos_h = insts[start..at].iter().position(|&x| x == ih)?;
    let first = start + pos_l.min(pos_h);
    if insts[first..at].iter().any(|&x| f.inst(x).writes_memory()) {
        return None;
    }
    // Not `aligned`: the words were only known aligned to 8, if that.
    let keep = MemFlags::NOTRAP.0 | MemFlags::READONLY.0 | MemFlags::SCOPED.0;
    Some((pl, ol, MemFlags(fl.0 & fh.0 & keep), at))
}

/// Two adjacent 4-byte loads put together as `lo | hi << 32` are one
/// 8-byte load (little-endian on both targets):
///
/// ```text
/// a = load.i32 p               w = load.i64 p
/// b = load.i32 p+4        =>
/// w = uext a | uext b << 32
/// ```
/// Both halves are loaded in the block of the `or`, and nothing writes
/// memory between the first of them and the `or`, where the wide load goes.
pub fn join_words(f: &mut Function) -> bool {
    let mut changed = false;
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let mut k = 2;
        while k < f.blocks[b.index()].insts.len() {
            if let Some((p, off, flags)) = find_halves(f, b, k) {
                let l = f.blocks[b.index()].insts[k];
                let (ni, nv) = make1(f, InstData::Load { ty: Type::I64, flags, addr: p, offset: off }, Type::I64);
                let old = f.first_result(l);
                f.replace_uses(old, nv);
                f.blocks[b.index()].insts[k] = ni;
                changed = true;
            }
            k += 1;
        }
    }
    if changed {
        resolve_aliases(f);
    }
    changed
}

/// The `or` at position `k` of `b` joins two adjacent 4-byte loads: the
/// address of the low one and the flags of the 8-byte load to make.
fn find_halves(f: &Function, b: Block, k: usize) -> Option<(Value, i32, MemFlags)> {
    let insts = &f.blocks[b.index()].insts;
    let InstData::Binary { op: BinaryOp::Bor, args: [x, y] } = *f.inst(insts[k]) else { return None };
    if f.value_type(x) != Type::I64 {
        return None;
    }
    let def = |v: Value| -> Option<InstData> {
        let ValueDef::Result(i, 0) = f.value_def(f.resolve(v)) else { return None };
        Some(*f.inst(i))
    };
    // A zero-extended 4-byte load: its instruction, flags and address.
    let half = |v: Value| -> Option<(Inst, MemFlags, Value, i32)> {
        let InstData::Unary { op: UnaryOp::Uext, arg, .. } = def(v)? else { return None };
        let ValueDef::Result(i, 0) = f.value_def(f.resolve(arg)) else { return None };
        match *f.inst(i) {
            InstData::Load { ty: Type::I32, flags, addr, offset } if !flags.contains(MemFlags::VOLATILE) => {
                Some((i, flags, f.resolve(addr), offset))
            }
            _ => None,
        }
    };
    for (lo, hi) in [(x, y), (y, x)] {
        let Some(InstData::Binary { op: BinaryOp::Ishl, args: [h, s] }) = def(hi) else { continue };
        if iconst_of(f, s).map(|(_, bits)| bits) != Some(32) {
            continue;
        }
        let (Some((il, fl, pl, ol)), Some((ih, fh, ph, oh))) = (half(lo), half(h)) else { continue };
        if pl != ph || oh as i64 != ol as i64 + 4 {
            continue;
        }
        let start = k.saturating_sub(WINDOW);
        let pos_l = insts[start..k].iter().position(|&i| i == il)?;
        let pos_h = insts[start..k].iter().position(|&i| i == ih)?;
        let first = start + pos_l.min(pos_h);
        if insts[first..k].iter().any(|&i| f.inst(i).writes_memory()) {
            return None;
        }
        // Not `aligned`: the halves were only known aligned to 4, if that.
        let keep = MemFlags::NOTRAP.0 | MemFlags::READONLY.0 | MemFlags::SCOPED.0 | MemFlags::STACK.0;
        return Some((pl, ol, MemFlags(fl.0 & fh.0 & keep)));
    }
    None
}
