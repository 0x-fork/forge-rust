//! Parallel-move sequentialization.
//!
//! A parallel move `{d1 <- s1, d2 <- s2, ...}` reads every source before
//! writing any destination. [`sequentialize`] turns it into an equivalent
//! sequence of ordinary moves, breaking cycles with a single scratch
//! location ([`Loc::Scratch`], a register the ISA reserves for this).

use crate::reg::PReg;

/// A value location after register allocation.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Loc {
    Reg(PReg),
    /// A spill slot (index; 8 bytes each). The ISA maps it to a frame offset.
    Stack(u32),
    /// The ISA's reserved scratch register (an integer register wide enough
    /// to hold any spillable value).
    Scratch,
    /// A spilled rematerializable value (vreg number): a "load" from it
    /// recomputes the value (e.g. re-materializes a constant). Only ever a
    /// move source.
    Remat(u32),
}

/// Sequentializes the parallel move `moves` (`(src, dst)` pairs with
/// distinct destinations) and appends the result to `out`. `work` is
/// scratch space.
pub fn sequentialize(moves: &[(Loc, Loc)], work: &mut Vec<(Loc, Loc)>, out: &mut Vec<(Loc, Loc)>) {
    work.clear();
    work.extend(moves.iter().copied().filter(|(s, d)| s != d));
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
        // and redirect its readers.
        let d = work[0].1;
        out.push((d, Loc::Scratch));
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
        sequentialize(moves, &mut work, &mut out);
        // Simulate.
        let key = |l: Loc| match l {
            Loc::Reg(p) => p.0 as usize,
            Loc::Stack(s) => 100 + s as usize,
            Loc::Scratch => 999,
            Loc::Remat(v) => 500 + v as usize,
        };
        let mut st: Vec<i64> = (0..1000).map(|i| i as i64).collect();
        let init = st.clone();
        for (s, d) in &out {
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
}
