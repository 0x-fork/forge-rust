//! Replace a byte jump table of constant-producing arms with a byte lookup.
//! After allocation the arms' parallel copies have concrete destinations.

use super::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

fn target(ec: &EmitCtx, fx: Fixup) -> Option<u32> {
    match fx.kind {
        FixKind::Gone => None,
        FixKind::B26At | FixKind::B19At | FixKind::B14At => Some(fx.label),
        _ => Some(ec.label_off[ec.forward[fx.label as usize] as usize]),
    }
}

struct Lookup {
    bits: u128,
    dest: u32,
    end: u32,
    branches: SmallVec<[usize; 16]>,
}

/// The case bodies must exactly fill the space after the table. Each is
/// MOVZ of a byte into the same register, then B to the common continuation.
/// The last may fall through. If it branches, its branch stays in place.
fn lookup(ec: &EmitCtx, base: u32, table: &[Fixup], entries: &[u32], direct: &FxHashMap<u32, usize>) -> Option<Lookup> {
    if !(4..=16).contains(&table.len()) || base < 16 || table.iter().enumerate().any(|(j, fx)| fx.at != base + j as u32) {
        return None;
    }
    let word = |p: u32| u32::from_le_bytes(ec.code[p as usize..p as usize + 4].try_into().unwrap());
    let adr = base - 16;
    let ldr = word(adr + 4);
    if word(adr) != enc_adr(16, 16)
        || ldr != enc_ldst_reg(ldst_base_load(LoadOp::U8), 17, 16, (ldr >> 16) & 31, 3, false)
        || word(adr + 8) != enc_alu_rrr_shift(AluOp::Add, Size::X, 16, 16, 17, ShiftOp::Lsl, 2)
        || word(adr + 12) != enc_br(16)
    {
        return None;
    }
    let mut arms: SmallVec<[u32; 16]> = table.iter().map(|fx| ec.label_off[ec.forward[fx.label as usize] as usize]).collect();
    arms.sort_unstable();
    let first = arms[0];
    let end = arms.last()?.checked_add(4)?;
    if first != align_up(base + table.len() as u32, 4) || end as usize > ec.code.len() {
        return None;
    }
    // Every incoming branch, table entry or unwind edge into this range
    // must belong to this table. Relocations and literal fixups in the
    // range also preclude removing it.
    let lo = entries.partition_point(|&p| p <= adr);
    let hi = entries.partition_point(|&p| p < end);
    if entries[lo..hi] != arms[..] {
        return None;
    }
    arms.dedup();
    if arms.len() < 3 { return None; }
    let dest = word(first) & 31;
    let branch = |at| {
        let &k = direct.get(&at)?;
        if word(at) & 0xfc00_0000 != enc_b(0) { return None; }
        Some((k, target(ec, ec.fixups[k])?))
    };
    let (_, join) = branch(first + 4)?;
    let mut branches = SmallVec::new();
    for (j, &pc) in arms.iter().enumerate() {
        // Ignore sf. Both writes leave an unsigned byte in the full X register.
        if pc != first + 8 * j as u32 || word(pc) & 0x7fff_e01f != (0x5280_0000 | dest) {
            return None;
        }
        if pc + 4 != end {
            let (k, t) = branch(pc + 4)?;
            if t != join { return None; }
            branches.push(k);
        } else if end != join && branch(end)?.1 != join {
            return None;
        }
    }
    let mut bits = 0;
    for (j, &fx) in table.iter().enumerate() {
        bits |= u128::from((word(target(ec, fx)?) >> 5) & 255) << (8 * j);
    }
    Some(Lookup { bits, dest, end, branches })
}

pub(super) fn fold(ec: &mut EmitCtx) -> u32 {
    if !ec.fixups.iter().any(|fx| matches!(fx.kind, FixKind::Jt8 { .. })) { return 0; }
    let mut entries = Vec::with_capacity(ec.fixups.len());
    let mut direct = FxHashMap::default();
    for (k, &fx) in ec.fixups.iter().enumerate() {
        if let Some(t) = target(ec, fx) {
            entries.push(t);
            if matches!(fx.kind, FixKind::B26 | FixKind::B26At) {
                direct.insert(fx.at, k);
            }
        }
    }
    for &(pc, pad, _) in &ec.call_sites {
        entries.extend([pc, ec.label_off[ec.forward[pad as usize] as usize]]);
    }
    entries.extend(ec.relocs.iter().map(|r| r.offset));
    entries.extend(ec.pool_fix.iter().map(|f| f.0));
    entries.extend_from_slice(&ec.win_epilogues);
    entries.sort_unstable();

    let mut cuts = Vec::new();
    let mut removed = 0;
    let mut k = 0;
    while k < ec.fixups.len() {
        let FixKind::Jt8 { base, .. } = ec.fixups[k].kind else { k += 1; continue };
        let first = k;
        while k < ec.fixups.len() && matches!(ec.fixups[k].kind, FixKind::Jt8 { base: b, .. } if b == base) { k += 1; }
        let Some(plan) = lookup(ec, base, &ec.fixups[first..k], &entries, &direct) else { continue };
        let adr = base - 16;
        let size = (k - first).next_power_of_two() as u32;
        let literal = intern_literal(&mut ec.pool, plan.bits, size);
        ec.pool_fix.push((adr, literal));
        ec.code[adr as usize..adr as usize + 4].copy_from_slice(&enc_adr(16, 0).to_le_bytes());
        // Existing LDRB [x16, index], with the case result as destination.
        ec.code[adr as usize + 4] = (ec.code[adr as usize + 4] & !31) | plan.dest as u8;
        for fx in &mut ec.fixups[first..k] { fx.kind = FixKind::Gone; }
        removed += 3 + 2 * plan.branches.len() as u32; // ADD, BR, MOVs and interior branches
        for j in plan.branches { ec.fixups[j].kind = FixKind::Gone; }
        cuts.push((adr + 8, plan.end, adr + 8, adr + 8));
    }
    if !cuts.is_empty() {
        cuts.sort_unstable();
        let mut state = vec![0; ec.code.len() / 4];
        for &(start, end, _, _) in &cuts { state[start as usize / 4..end as usize / 4].fill(1); }
        for p in &mut ec.label_off {
            if let Some(&(start, end, _, _)) = cuts.get(cuts.partition_point(|c| c.1 <= *p))
                && *p >= start
            {
                *p = end;
            }
        }
        remove_code(ec, &cuts, &state);
    }
    removed
}

#[cfg(test)]
mod tests {
    use super::*;

    fn four_cases() -> EmitCtx {
        let mut words = vec![
            enc_adr(16, 16),
            enc_ldst_reg(ldst_base_load(LoadOp::U8), 17, 16, 0, 3, false),
            enc_alu_rrr_shift(AluOp::Add, Size::X, 16, 16, 17, ShiftOp::Lsl, 2),
            enc_br(16),
            0, // four table entries
        ];
        let mut fixups = Vec::new();
        for (i, label) in [2, 0, 3, 1].into_iter().enumerate() {
            fixups.push(Fixup { at: 16 + i as u32, label, kind: FixKind::Jt8 { base: 16, table: 0 }, src: NONE });
        }
        for (i, v) in [0, 255, 8, 128].into_iter().enumerate() {
            words.push(enc_movwide(2, if i % 2 == 0 { Size::W } else { Size::X }, 0, v, 0));
            if i != 3 {
                fixups.push(Fixup { at: words.len() as u32 * 4, label: 4, kind: FixKind::B26, src: NONE });
                words.push(enc_b(0));
            }
        }
        words.push(RET);
        EmitCtx {
            code: words.into_iter().flat_map(u32::to_le_bytes).collect(),
            label_off: vec![20, 28, 36, 44, 48],
            forward: (0..5).collect(),
            fixups,
            ..Default::default()
        }
    }

    #[test]
    fn case_entries_relocations_and_landing_pads_block_removal() {
        let mut ec = four_cases();
        assert_eq!(fold(&mut ec), 9);
        assert_eq!(ec.pool[0].bits.to_le_bytes()[..4], [8, 0, 128, 255]);
        assert_eq!(ec.code.len(), 12); // ADR, LDRB, RET
        assert_eq!(ec.label_off, [8; 5]);
        for extra in [
            Fixup { at: 48, label: 1, kind: FixKind::B26, src: NONE },
            Fixup { at: 48, label: 24, kind: FixKind::B19At, src: NONE },
            Fixup { at: 48, label: 1, kind: FixKind::Jt32 { base: 48 }, src: NONE },
        ] {
            let mut ec = four_cases();
            ec.fixups.push(extra);
            assert_eq!(fold(&mut ec), 0);
        }
        let mut ec = four_cases();
        ec.call_sites.push((0, 1, true));
        assert_eq!(fold(&mut ec), 0);
        let mut ec = four_cases();
        ec.relocs.push(Reloc { offset: 24, kind: RelocKind::Arm64Call26, target: RelocTarget::Func(forge_ir::FuncId(0)), addend: 0 });
        assert_eq!(fold(&mut ec), 0);
        let mut ec = four_cases();
        ec.win_epilogues.push(24);
        assert_eq!(fold(&mut ec), 0);
        let mut ec = four_cases();
        ec.pool_fix.push((24, 0));
        assert_eq!(fold(&mut ec), 0);
    }

    #[test]
    fn keeps_the_last_branch_to_an_out_of_line_continuation() {
        let mut ec = four_cases();
        ec.code[48..52].copy_from_slice(&enc_b(0).to_le_bytes());
        ec.code.extend_from_slice(&RET.to_le_bytes()); // a different fallthrough
        ec.code.extend_from_slice(&RET.to_le_bytes()); // the common target
        ec.label_off[4] = 56;
        ec.fixups.push(Fixup { at: 48, label: 4, kind: FixKind::B26, src: NONE });
        assert_eq!(fold(&mut ec), 9);
        let branch = *ec.fixups.last().unwrap();
        assert!(matches!(branch.kind, FixKind::B26));
        assert_eq!((branch.at, target(&ec, branch)), (8, Some(16)));
        assert_eq!(&ec.code[8..12], &enc_b(0).to_le_bytes());
    }

    #[test]
    fn cases_must_materialize_one_byte_into_the_same_register_and_rejoin() {
        for word in [enc_movwide(2, Size::X, 0, 256, 0), enc_movwide(2, Size::W, 1, 8, 0), enc_movwide(2, Size::W, 0, 1, 1)] {
            let mut ec = four_cases();
            ec.code[28..32].copy_from_slice(&word.to_le_bytes());
            assert_eq!(fold(&mut ec), 0);
        }
        let mut ec = four_cases();
        ec.fixups[5].label = 0;
        assert_eq!(fold(&mut ec), 0);
    }
}
