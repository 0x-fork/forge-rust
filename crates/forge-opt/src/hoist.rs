//! Hoists a computation both sides of a branch make.
//!
//! ```text
//! d: brif c, y, x              d: s = fadd a, b
//! y: s1 = fadd a, b; ...  =>      brif c, y, x
//!    brif c2, body, x          y: ...; brif c2, body, x
//! x: s2 = fadd a, b; ...       x: ... (uses s)
//! ```
//! `y` is entered only from `d`, and `d` is the immediate dominator of `x`
//! (which may also be reached through `y`): every path leaving `d` computes
//! the value, so computing it in `d` costs nothing and makes the copy in
//! `x` redundant. This is the shape of a rotated `while i < n && f(a, b)`
//! loop whose exit recomputes `f`'s operand: the exit reuses the value of
//! the last test instead.
//!
//! Only arithmetic is hoisted: compares stay next to their branches and
//! constants are free.

use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

/// Instructions looked at in each block.
const WINDOW: usize = 12;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    let entry = f.entry_block();
    // Cheap pre-check: a branch whose successors both start with arithmetic
    // is needed (blocks are scanned in full below).
    let candidate = |f: &Function, i: Inst| match *f.inst(i) {
        InstData::Binary { op, .. } => !op.can_trap(),
        InstData::Unary { .. } => true,
        _ => false,
    };
    let mut todo: Vec<(Block, Block, Block)> = Vec::new();
    for &d in &f.layout {
        let Some(t) = f.terminator(d) else { continue };
        let InstData::Brif { then_dest, else_dest, .. } = *f.inst(t) else { continue };
        let (s1, s2) = (then_dest.block, else_dest.block);
        if s1 == s2 || s1 == d || s2 == d || Some(s1) == entry || Some(s2) == entry {
            continue;
        }
        let has = |b: Block| f.block_insts(b).iter().take(WINDOW).any(|&i| candidate(f, i));
        if has(s1) && has(s2) {
            todo.push((d, s1, s2));
        }
    }
    if todo.is_empty() {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    let mut changed = false;
    for (d, s1, s2) in todo {
        for (y, x) in [(s1, s2), (s2, s1)] {
            if cfg.preds(y) != [d] || dt.idom(x) != Some(d) || !dt.is_reachable(d) {
                continue;
            }
            let mut k = 0;
            while k < f.blocks[x.index()].insts.len().min(WINDOW) {
                let xi = f.blocks[x.index()].insts[k];
                k += 1;
                if !candidate(f, xi) {
                    continue;
                }
                resolve_args(f, xi);
                // Operands come from above `x`.
                let mut local = false;
                f.for_each_arg(xi, |v| {
                    local |= match f.values[v.index()].def {
                        ValueDef::Param(pb, _) => pb == x,
                        ValueDef::Result(di, _) => f.block_insts(x).contains(&di),
                        _ => true,
                    }
                });
                if local {
                    continue;
                }
                let data = *f.inst(xi);
                let mut found = None;
                for j in 0..f.blocks[y.index()].insts.len().min(WINDOW) {
                    let yi = f.blocks[y.index()].insts[j];
                    if candidate(f, yi) {
                        resolve_args(f, yi);
                        if *f.inst(yi) == data {
                            found = Some((j, yi));
                            break;
                        }
                    }
                }
                let Some((j, yi)) = found else { continue };
                f.blocks[y.index()].insts.remove(j);
                let at = f.blocks[d.index()].insts.len() - 1;
                f.blocks[d.index()].insts.insert(at, yi);
                let (old, new) = (f.first_result(xi), f.first_result(yi));
                f.replace_uses(old, new);
                k -= 1;
                f.blocks[x.index()].insts.remove(k);
                changed = true;
            }
        }
    }
    if changed {
        resolve_aliases(f);
    }
    changed
}
