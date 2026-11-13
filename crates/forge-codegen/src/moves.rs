//! Parallel-move sequentialization.
//!
//! A parallel move `{d1 <- s1, d2 <- s2, ...}` reads every source before
//! writing any destination. [`sequentialize`] turns it into an equivalent
//! sequence of ordinary moves, breaking cycles with a single scratch
//! location ([`Loc::Scratch`], a register the ISA reserves for this). Each
//! move carries a tag (the register allocator uses the value's
//! [`crate::RegClass`], so the ISA knows how many bits to copy); the move
//! saving a location into the scratch gets the tag of the value it saves.

use crate::reg::PReg;

/// A value location after register allocation.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Loc {
    Reg(PReg),
    /// A spill slot: offset in 8-byte units from the start of the spill
    /// area (which the ISA aligns to 16 bytes). Values of class
    /// [`crate::RegClass::Vector`] take two units at an even index.
    Stack(u32),
    /// The ISA's reserved scratch register (an integer register wide enough
    /// to hold any 64-bit value). The register allocator never leaves a
    /// `Vector`-class move with this location: it breaks 128-bit cycles
    /// through a dedicated 16-byte spill slot instead.
    Scratch,
    /// A spilled rematerializable value (vreg number): a "load" from it
    /// recomputes the value (e.g. re-materializes a constant). Only ever a
    /// move source.
    Remat(u32),
}

/// Sequentializes the parallel move `moves` (`(src, dst, tag)` triples with
/// distinct destinations) and appends the result to `out`. `work` is
/// scratch space.
pub fn sequentialize<T: Copy + std::fmt::Debug>(
    moves: &[(Loc, Loc, T)],
    work: &mut Vec<(Loc, Loc, T)>,
    out: &mut Vec<(Loc, Loc, T)>,
) {
    work.clear();
    work.extend(moves.iter().copied().filter(|(s, d, _)| s != d));
    debug_assert!(
        {
            let mut ds: Vec<Loc> = work.iter().map(|m| m.1).collect();
            let n = ds.len();
            ds.sort_by_key(|l| format!("{l:?}"));
            ds.dedup();
            ds.len() == n
        },
        "parallel move with duplicate destinations: {moves:?}"
    );
    while !work.is_empty() {
        // Emit any move whose destination is not read by another pending move.
        let mut progressed = false;
        let mut i = 0;
        while i < work.len() {
            let d = work[i].1;
            if !work.iter().any(|m| m.0 == d) {
                out.push(work.swap_remove(i));
                progressed = true;
            } else {
                i += 1;
            }
        }
        if progressed {
            continue;
        }
        // Only cycles remain: save one destination in the scratch location
        // (with the tag of the value it holds, i.e. of a move reading it)
        // and redirect its readers.
        let d = work[0].1;
        let tag = work.iter().find(|m| m.0 == d).map_or(work[0].2, |m| m.2);
        out.push((d, Loc::Scratch, tag));
        for m in work.iter_mut() {
            if m.0 == d {
                m.0 = Loc::Scratch;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(moves: &[(Loc, Loc)]) {
        let mut out = Vec::new();
        let mut work = Vec::new();
        let tagged: Vec<(Loc, Loc, ())> = moves.iter().map(|&(s, d)| (s, d, ())).collect();
        sequentialize(&tagged, &mut work, &mut out);
        // Simulate.
        let key = |l: Loc| match l {
            Loc::Reg(p) => p.0 as usize,
            Loc::Stack(s) => 100 + s as usize,
            Loc::Scratch => 999,
            Loc::Remat(v) => 500 + v as usize,
        };
        let mut st: Vec<i64> = (0..1000).map(|i| i as i64).collect();
        let init = st.clone();
        for (s, d, _) in &out {
            st[key(*d)] = st[key(*s)];
        }
        for (s, d) in moves {
            assert_eq!(st[key(*d)], init[key(*s)], "{moves:?} -> {out:?}");
        }
    }

    #[test]
    fn cycles_and_fanout() {
        let r = |n| Loc::Reg(PReg(n));
        run(&[(r(0), r(1)), (r(1), r(2)), (r(2), r(0))]);
        run(&[(r(0), r(1)), (r(1), r(0))]);
        run(&[(r(0), r(1)), (r(0), r(2)), (r(1), r(3)), (r(3), r(0))]);
        run(&[(Loc::Stack(1), Loc::Stack(2)), (Loc::Stack(2), Loc::Stack(1)), (r(4), r(5))]);
        run(&[(r(0), r(1)), (r(1), r(0)), (r(2), r(3)), (r(3), r(2)), (r(4), r(2))].iter().copied().filter(|m| m.1 != r(2) || m.0 == r(3)).collect::<Vec<_>>());
    }

    #[test]
    fn scratch_save_takes_the_saved_value_tag() {
        // r0 holds a "wide" value moving to r1; r1 holds a narrow value
        // moving to r0. Whatever is saved in the scratch keeps its own tag.
        let r = |n| Loc::Reg(PReg(n));
        let moves = [(r(0), r(1), true), (r(1), r(0), false)];
        let (mut work, mut out) = (Vec::new(), Vec::new());
        sequentialize(&moves, &mut work, &mut out);
        let wide_of = |l: Loc| moves.iter().find(|m| m.0 == l).unwrap().2;
        for &(s, d, t) in &out {
            if d == Loc::Scratch {
                assert_eq!(t, wide_of(s), "{out:?}");
            } else {
                assert_eq!(t, moves.iter().find(|m| m.1 == d).unwrap().2, "{out:?}");
            }
        }
    }
}
