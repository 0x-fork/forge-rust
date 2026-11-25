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
use smallvec::SmallVec;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let a = value_eq_run(f) | eq_run(f, cx);
    ult_run(f) | a
}

/// `x` as `(n - 1) - i` or `n - (i + 1)`: returns `(n, i)`.
fn rev_index(f: &Function, x: Value) -> Option<(Value, Value)> {
    let &InstData::Binary { op: BinaryOp::Isub, args: [a, b] } = f.value_inst_data(x)? else { return None };
    let (a, b) = (f.resolve(a), f.resolve(b));
    // (n - 1) - i
    let minus_one = |v: Value| -> Option<Value> {
        match *f.value_inst_data(v)? {
            InstData::Binary { op: BinaryOp::Iadd, args: [n, k] } if iconst_of(f, k).is_some_and(|(ty, c)| c == mask(ty, u128::MAX)) => Some(f.resolve(n)),
            InstData::Binary { op: BinaryOp::Isub, args: [n, k] } if iconst_of(f, k).is_some_and(|(_, c)| c == 1) => Some(f.resolve(n)),
            _ => None,
        }
    };
    if let Some(n) = minus_one(a) {
        return Some((n, b));
    }
    // n - (i + 1)
    if let Some(&InstData::Binary { op: BinaryOp::Iadd, args: [i, k] }) = f.value_inst_data(b)
        && iconst_of(f, k).is_some_and(|(_, c)| c == 1)
    {
        return Some((a, f.resolve(i)));
    }
    None
}

/// Order facts: below a branch that proves `i ult n` (single-predecessor
/// target, dominated blocks), a bounds check of the reversed index
/// `(n - 1) - i` against `n` is true (`slice::reverse`, `iter().rev()`
/// indexing): `i < n` means `n >= 1` and `n - 1 - i` in `[0, n - 1]`.
fn ult_run(f: &mut Function) -> bool {
    // (target block, i, n)
    let mut facts: Vec<(Block, Value, Value)> = Vec::new();
    for &b in &f.layout {
        let Some(term) = f.terminator(b) else { continue };
        let InstData::Brif { cond, then_dest, else_dest } = *f.inst(term) else { continue };
        if then_dest.block == else_dest.block {
            continue;
        }
        let Some(&InstData::Icmp { cc, args: [x, y] }) = f.value_inst_data(cond) else { continue };
        let (x, y) = (f.resolve(x), f.resolve(y));
        let fact = match cc {
            IntCC::Ult => Some((then_dest.block, x, y)),
            IntCC::Ugt => Some((then_dest.block, y, x)),
            IntCC::Uge => Some((else_dest.block, x, y)),
            IntCC::Ule => Some((else_dest.block, y, x)),
            _ => None,
        };
        if let Some(fa) = fact {
            facts.push(fa);
        }
    }
    if facts.is_empty() {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    // Blocks where each fact holds.
    let mut holds: Vec<SmallVec<[(Value, Value); 2]>> = vec![SmallVec::new(); f.blocks.len()];
    let mut budget: usize = 100_000;
    for (t, i, n) in facts {
        if cfg.preds(t).len() != 1 || dt.idom(t).is_none() {
            continue;
        }
        let mut stack = vec![t];
        while let Some(b) = stack.pop() {
            budget = budget.saturating_sub(1);
            if budget == 0 {
                break;
            }
            if holds[b.index()].len() < 8 {
                holds[b.index()].push((i, n));
            }
            stack.extend(dt.children[b.index()].iter().copied());
        }
    }
    let mut changed = false;
    for b in f.layout.clone() {
        if holds[b.index()].is_empty() {
            continue;
        }
        let mut idx = 0;
        while idx < f.blocks[b.index()].insts.len() {
            let ins = f.blocks[b.index()].insts[idx];
            idx += 1;
            let InstData::Icmp { cc, args: [x, y] } = *f.inst(ins) else { continue };
            let (x, y) = (f.resolve(x), f.resolve(y));
            // Normalize to `lhs ult rhs` being the in-bounds outcome.
            let (lhs, rhs, want) = match cc {
                IntCC::Ult => (x, y, true),
                IntCC::Ugt => (y, x, true),
                IntCC::Uge => (x, y, false),
                IntCC::Ule => (y, x, false),
                _ => continue,
            };
            let Some((n, i)) = rev_index(f, lhs) else { continue };
            if n != rhs || !holds[b.index()].iter().any(|&(fi, fn_)| fi == i && fn_ == n) {
                continue;
            }
            let r = f.first_result(ins);
            let Some((ci, cv)) = make_const(f, Type::I8, want as u128) else { continue };
            // Replace the compare in place by the constant.
            f.blocks[b.index()].insts[idx - 1] = ci;
            f.replace_uses(r, cv);
            changed = true;
        }
    }
    if changed {
        // The uses of the folded compares (the `brif`s below them).
        f.resolve_all_aliases();
    }
    changed
}

fn eq_run(f: &mut Function, _cx: &PassCtx) -> bool {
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
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    let mut changed = false;
    let mut budget: usize = 200_000;
    let mut stack: Vec<Block> = Vec::new();
    for (target, x, ty, k) in facts {
        if cfg.preds(target).len() != 1 || dt.idom(target).is_none() {
            continue;
        }
        let x = f.resolve(x);
        let Some((ci, cv)) = make_const(f, ty, k) else { continue };
        let mut memo = rustc_hash::FxHashMap::default();
        memo.insert(x, Some(k));
        let mut constants = vec![ci];
        let mut replacements = rustc_hash::FxHashMap::default();
        replacements.insert(x, cv);
        let mut eval_budget = 4096;
        let mut used = false;
        stack.clear();
        stack.push(target);
        while let Some(b) = stack.pop() {
            for idx in 0..f.blocks[b.index()].insts.len() {
                let i = f.blocks[b.index()].insts[idx];
                budget = budget.saturating_sub(1);
                resolve_args(f, i);
                let mut args: SmallVec<[Value; 4]> = SmallVec::new();
                f.for_each_arg(i, |v| args.push(v));
                for v in args {
                    if replacements.contains_key(&v) || iconst_of(f, v).is_some() { continue; }
                    if let Some(bits) = constant_under(f, v, &mut memo, 16, &mut eval_budget)
                        && let Some((inst, value)) = make_const(f, f.value_type(v), bits) {
                        constants.push(inst);
                        replacements.insert(v, value);
                    }
                }
                f.map_args(i, |v| match replacements.get(&v) {
                    Some(&value) => { used = true; value },
                    None => v,
                });
            }
            stack.extend(dt.children[b.index()].iter().copied());
        }
        if used {
            f.blocks[target.index()].insts.splice(0..0, constants);
            changed = true;
        }
        if budget == 0 {
            break;
        }
    }
    changed
}

fn value_eq_run(f: &mut Function) -> bool {
    let mut facts = Vec::new();
    for &b in &f.layout {
        let Some(term) = f.terminator(b) else { continue };
        let InstData::Brif { cond, then_dest, else_dest } = *f.inst(term) else { continue };
        if then_dest.block == else_dest.block { continue; }
        let Some(&InstData::Icmp { cc: cc @ (IntCC::Eq | IntCC::Ne), args: [x, y] }) = f.value_inst_data(cond) else { continue };
        let (x, y) = (f.resolve(x), f.resolve(y));
        if x == y || iconst_of(f, x).is_some() || iconst_of(f, y).is_some() { continue; }
        let target = if cc == IntCC::Eq { then_dest.block } else { else_dest.block };
        let (mut x, mut y) = (x, y);
        loop {
            let (from, to) = if x.index() > y.index() { (x, y) } else { (y, x) };
            if from != to { facts.push((target, from, to)); }
            // Equal injective extensions also prove the narrow operands
            // equal. Match lowering commonly compares extended enum tags
            // but switches on their original byte values.
            match (f.value_inst_data(x), f.value_inst_data(y)) {
                (Some(&InstData::Unary { op: op1 @ (UnaryOp::Uext | UnaryOp::Sext), arg: a, .. }),
                 Some(&InstData::Unary { op: op2, arg: b, .. }))
                    if op1 == op2 && f.value_type(a) == f.value_type(b) => {
                        x = f.resolve(a);
                        y = f.resolve(b);
                    }
                _ => break,
            }
        }
    }
    if facts.is_empty() { return false; }
    let ana = analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    let mut changed = false;
    let mut budget = 200_000usize;
    for (target, from, to) in facts {
        if cfg.preds(target).len() != 1 || dt.idom(target).is_none() { continue; }
        let mut stack = vec![target];
        while let Some(b) = stack.pop() {
            for idx in 0..f.blocks[b.index()].insts.len() {
                if budget == 0 { return changed; }
                budget -= 1;
                let i = f.blocks[b.index()].insts[idx];
                resolve_args(f, i);
                let cancels = matches!(f.inst(i), InstData::Binary { op: BinaryOp::Bxor | BinaryOp::Isub, args: [a, b] }
                    if (*a == from && *b == to) || (*a == to && *b == from));
                if cancels || matches!(f.inst(i), InstData::Icmp { .. } | InstData::Switch { .. }) {
                    f.map_args(i, |v| if v == from { changed = true; to } else { v });
                }
            }
            stack.extend(dt.children[b.index()].iter().copied());
        }
    }
    changed
}

fn constant_under(f: &Function, v: Value, memo: &mut rustc_hash::FxHashMap<Value, Option<u128>>, depth: u32, budget: &mut usize) -> Option<u128> {
    let v = f.resolve(v);
    if let Some(&value) = memo.get(&v) { return value; }
    if let Some((_, k)) = iconst_of(f, v) { return Some(k); }
    if depth == 0 || *budget == 0 || !f.value_type(v).is_int() { return None; }
    *budget -= 1;
    let value = (|| {
        let data = *f.value_inst_data(v)?;
        if !data.is_pure() { return None; }
        let mut get = |a| constant_under(f, a, memo, depth - 1, budget);
        match data {
            InstData::Unary { op, ty, arg } => crate::fold::unary(op, f.value_type(arg), ty, get(arg)?),
            InstData::Binary { op, args: [a, b] } => crate::fold::binary(op, f.value_type(v), get(a)?, get(b)?),
            InstData::Icmp { cc, args: [a, b] } => Some(crate::fold::icmp(cc, f.value_type(a), get(a)?, get(b)?) as u128),
            InstData::Select { cond, args: [a, b] } => { let c = get(cond)?; get(if c != 0 { a } else { b }) },
            _ => None,
        }
    })();
    memo.insert(v, value);
    value
}
