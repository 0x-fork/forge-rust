//! Equality propagation: below a branch that proves `x == C`, uses of `x`
//! become the constant `C`.
//!
//! ```text
//! b:  c = icmp ne len, 8              b:  c = icmp ne len, 8
//!     brif c, no, yes                     brif c, no, yes
//! yes: r = call memcmp(p, q, len)    yes: k = iconst 8
//!                                         r = call memcmp(p, q, k)
//! ```
//! This is the shape of slice/str equality (`len` check, then a compare of
//! `size_of_val(self)` bytes): with a constant length, instcombine expands
//! the `memcmp`. Facts come from `brif` on `icmp eq/ne x, C` and from
//! `switch` cases; the proven edge's target must have that branch as its
//! only predecessor, and only blocks it dominates are rewritten.

use forge_ir::*;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    // (target block, value, type, constant bits)
    let mut facts: Vec<(Block, Value, Type, u128)> = Vec::new();
    for &b in &f.layout {
        let Some(term) = f.terminator(b) else { continue };
        match *f.inst(term) {
            InstData::Brif { cond, then_dest, else_dest } => {
                let Some(InstData::Icmp { cc: cc @ (IntCC::Eq | IntCC::Ne), args: [x, y] }) = f.value_inst_data(cond).copied() else {
                    continue;
                };
                let (x, k) = match (iconst_of(f, x), iconst_of(f, y)) {
                    (None, Some((_, k))) => (x, k),
                    (Some((_, k)), None) => (y, k),
                    _ => continue,
                };
                let dest = if cc == IntCC::Eq { then_dest } else { else_dest };
                if then_dest.block != else_dest.block {
                    facts.push((dest.block, x, f.value_type(x), k));
                }
            }
            InstData::Switch { arg, table } => {
                if iconst_of(f, arg).is_some() {
                    continue;
                }
                let sw = &f.switches[table.index()];
                let ty = f.value_type(arg);
                for (i, &(k, bc)) in sw.cases.iter().enumerate() {
                    let unique = bc.block != sw.default.block
                        && sw.cases.iter().enumerate().all(|(j, &(_, o))| j == i || o.block != bc.block);
                    if unique {
                        facts.push((bc.block, arg, ty, mask(ty, k as u128)));
                    }
                }
            }
            _ => {}
        }
    }
    if facts.is_empty() {
        return false;
    }
    let (cfg, dt) = cfg_dom(f);
    let mut changed = false;
    let mut budget: usize = 200_000;
    let mut stack: Vec<Block> = Vec::new();
    for (target, x, ty, k) in facts {
        if cfg.preds(target).len() != 1 || dt.idom(target).is_none() {
            continue;
        }
        let Some((ci, cv)) = make_const(f, ty, k) else { continue };
        let mut used = false;
        stack.clear();
        stack.push(target);
        while let Some(b) = stack.pop() {
            for idx in 0..f.blocks[b.index()].insts.len() {
                let i = f.blocks[b.index()].insts[idx];
                budget = budget.saturating_sub(1);
                f.map_args(i, |v| {
                    if v == x {
                        used = true;
                        cv
                    } else {
                        v
                    }
                });
            }
            stack.extend(dt.children[b.index()].iter().copied());
        }
        if used {
            f.blocks[target.index()].insts.insert(0, ci);
            changed = true;
        }
        if budget == 0 {
            break;
        }
    }
    changed
}
