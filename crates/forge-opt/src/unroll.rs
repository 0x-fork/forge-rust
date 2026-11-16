//! Full unrolling of small loops with a constant trip count (O3).
//!
//! Handles loops whose only exit is the header's `brif` on
//! `icmp cc i, N` (either operand order), where `i` is a header param that
//! starts at a constant and is advanced by `iadd i, step` (constant) on every
//! back edge, and `N` is a constant. The trip count is found by simulating
//! the induction variable (bounded). The loop body is cloned once per
//! iteration (back edges go to the next copy's header) followed by a final
//! header copy that jumps to the exit; constant folding and CFG
//! simplification then clean up the copies.

use forge_ir::analysis::{Cfg, DomTree, LoopInfo};
use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::util::*;
use crate::{OptLevel, PassCtx, fold};

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let (max_trips, budget) = match cx.level {
        OptLevel::O3 => (16, 400),
        _ => (8, 48),
    };
    // Unrolling an outer loop gives its inner loops constant bounds (e.g.
    // `for i in 0..5 { for j in i+1..5 {..} }`); fold constants and retry.
    let mut changed = false;
    for _ in 0..3 {
        if !unroll(f, max_trips, budget) {
            break;
        }
        changed = true;
        // Copies' header params have one constant incoming value; CFG
        // simplification turns them into constants, then fold.
        crate::run_pass("cfg_simplify", f, cx);
        crate::run_pass("instcombine", f, cx);
    }
    changed
}

struct Plan {
    header: Block,
    blocks: Vec<Block>,
    trips: u32,
    /// Edge of the header's brif that exits the loop (0 = then, 1 = else).
    exit_edge: usize,
    /// Loop values used outside the loop, with the exit target that
    /// dominates those uses (see [`exit_values`]).
    carried: Vec<(Block, Value)>,
}

fn analyze(f: &Function, cfg: &Cfg, dt: &DomTree, li: &LoopInfo, l: &forge_ir::analysis::Loop, max_trips: u32, budget: usize) -> Option<Plan> {
    let h = l.header;
    let mut in_loop = BitSet::new(f.blocks.len());
    for &b in &l.blocks {
        in_loop.insert(b.index());
    }
    // Nested loops are cloned along with the outer body (their own trip
    // counts are handled by a later round); `size` counts all their blocks.
    let _ = li;
    let size: usize = l.blocks.iter().map(|&b| f.block_insts(b).len()).sum();
    // The header's exit, plus possibly early exits from the body (e.g.
    // `iter().any(..)` over a constant array). With early exits, no value
    // defined in the loop may be used outside it except through branch
    // arguments: each copy passes its own values on its own exit edges.
    let mut early_exit = false;
    for &b in &l.blocks {
        for s in f.successors(b) {
            if !in_loop.contains(s.index()) && b != h {
                early_exit = true;
            }
        }
    }
    let t = f.terminator(h)?;
    let InstData::Brif { cond, then_dest, else_dest } = *f.inst(t) else { return None };
    let (tin, ein) = (in_loop.contains(then_dest.block.index()), in_loop.contains(else_dest.block.index()));
    if tin == ein {
        return None;
    }
    let exit_edge = if tin { 1 } else { 0 };
    // One entering edge.
    let outside: SmallVec<[Block; 2]> = cfg.preds(h).iter().copied().filter(|p| !in_loop.contains(p.index())).collect();
    if outside.len() != 1 {
        return None;
    }
    let pt = f.terminator(outside[0])?;
    let mut entry_edges = 0;
    let mut init_args: Option<ValueList> = None;
    for e in 0..num_edges(f, pt) {
        let bc = edge(f, pt, e);
        if bc.block == h {
            entry_edges += 1;
            init_args = Some(bc.args);
        }
    }
    if entry_edges != 1 {
        return None;
    }
    let init_args = init_args?;
    // Condition: `icmp cc i, N` with i a header param, or `brif i` itself
    // (= `i != 0`, e.g. a one-chunk `swap_nonoverlapping` loop). N is a
    // constant, or (for `eq`/`ne`, e.g. slice iterators `ptr == end`) any
    // loop-invariant value with the same symbolic base as i's start.
    let params = f.block_params(h);
    let cond_r = f.resolve(cond);
    let (cc, iv, nval, iv_left) = if params.contains(&cond_r) {
        (IntCC::Ne, cond_r, None, true)
    } else {
        let &InstData::Icmp { cc, args: [a, b] } = f.value_inst_data(cond)? else { return None };
        let (a, b) = (strip_nonnull(f, a), strip_nonnull(f, b));
        if params.contains(&a) && !params.contains(&b) {
            (cc, a, Some(b), true)
        } else if params.contains(&b) && !params.contains(&a) {
            (cc, b, Some(a), false)
        } else {
            return None;
        }
    };
    let ty = f.value_type(iv);
    let pidx = params.iter().position(|&p| p == iv)?;
    // A preheader may hand the start value on as its own param.
    let mut init_v = f.resolve(f.list(init_args)[pidx]);
    for _ in 0..4 {
        let ValueDef::Param(pb, i) = f.values[init_v.index()].def else { break };
        let &[pp] = cfg.preds(pb) else { break };
        let Some(pt) = f.terminator(pp) else { break };
        let mut src: SmallVec<[Value; 2]> = SmallVec::new();
        for e in 0..num_edges(f, pt) {
            let bc = edge(f, pt, e);
            if bc.block == pb {
                src.push(f.resolve(f.list(bc.args)[i as usize]));
            }
        }
        let &[v] = &src[..] else { break };
        init_v = v;
    }
    // Every back edge advances iv by the same constant.
    let mut step: Option<u128> = None;
    for &b in &l.blocks {
        let Some(bt) = f.terminator(b) else { return None };
        for e in 0..num_edges(f, bt) {
            let bc = edge(f, bt, e);
            if bc.block != h {
                continue;
            }
            let arg = f.resolve(f.list(bc.args)[pidx]);
            let &InstData::Binary { op: BinaryOp::Iadd, args: [x, y] } = f.value_inst_data(arg)? else { return None };
            // `iv + k` or `k + iv`.
            let k = if strip_nonnull(f, x) == iv {
                y
            } else if strip_nonnull(f, y) == iv {
                x
            } else {
                return None;
            };
            let s = const_expr(f, k, 0)?;
            if step.is_some_and(|p| p != s) {
                return None;
            }
            step = Some(s);
        }
    }
    let step = step?;
    let const_n = match nval {
        None => Some(0),
        Some(n) => const_expr(f, n, 0),
    };
    let mut trips = 0u32;
    if let (Some(n), Some(init)) = (const_n, const_expr(f, init_v, 0)) {
        // Constant bounds: simulate exactly in the IV's type.
        let mut x = init;
        loop {
            let c = if iv_left { fold::icmp(cc, ty, x, n) } else { fold::icmp(cc, ty, n, x) };
            let stay = if exit_edge == 1 { c } else { !c };
            if !stay {
                break;
            }
            trips += 1;
            if trips > max_trips || (trips as usize + 1) * size > budget {
                return None;
            }
            x = mask(ty, x.wrapping_add(step));
        }
    } else {
        // Symbolic bounds: same base, constant offsets, equality exit.
        let n = nval?;
        if !matches!(cc, IntCC::Eq | IntCC::Ne) || ty != Type::I64 {
            return None;
        }
        // N must be defined outside the loop.
        if let Some(ni) = f.value_inst(n) {
            if l.blocks.iter().any(|&b| f.block_insts(b).contains(&ni)) {
                return None;
            }
        }
        let (bi, mut x) = affine(f, init_v);
        let (bn, nk) = affine(f, n);
        if bi != bn || bi == AffBase::Const {
            return None;
        }
        let step = step as u64 as i64;
        if step == 0 {
            return None;
        }
        loop {
            let eq = x == nk;
            let c = if cc == IntCC::Eq { eq } else { !eq };
            let stay = if exit_edge == 1 { c } else { !c };
            if !stay {
                break;
            }
            trips += 1;
            if trips > max_trips || (trips as usize + 1) * size > budget {
                return None;
            }
            x = x.wrapping_add(step);
        }
    }
    // Last: this walks the whole function, and most loops were turned
    // down above.
    let carried = if early_exit && loop_values_used_outside(f, &l.blocks, &in_loop) {
        exit_values(f, cfg, dt, &l.blocks, &in_loop)?
    } else {
        Vec::new()
    };
    Some(Plan { header: h, blocks: l.blocks.clone(), trips, exit_edge, carried })
}

/// The value of `v` if it is an integer constant, or arithmetic on constants
/// that is not folded yet. The early pipeline ends with CFG simplification,
/// which turns block parameters with one incoming value into that value, and
/// nothing folds before this pass: the bound `len - (len & 7)` of an inlined
/// `Hasher::write` of 8 bytes is still spelled out.
fn const_expr(f: &Function, v: Value, depth: u32) -> Option<u128> {
    let v = f.resolve(v);
    if let Some((_, k)) = iconst_of(f, v) {
        return Some(k);
    }
    if depth >= 6 {
        return None;
    }
    let ty = f.value_type(v);
    if !ty.is_int() || ty.bits() > 64 {
        return None;
    }
    match *f.value_inst_data(v)? {
        InstData::Binary { op, args: [a, b] } => {
            if f.value_type(a) != ty || f.value_type(b) != ty {
                return None;
            }
            let (x, y) = (const_expr(f, a, depth + 1)?, const_expr(f, b, depth + 1)?);
            fold::binary(op, ty, x, y)
        }
        _ => None,
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum AffBase {
    Const,
    Slot(StackSlot),
    Sym(Symbol),
    Val(Value),
}

/// `v` as `base + offset` (looking through constant adds, `stack_addr`
/// offsets and `nonnull` markers).
fn affine(f: &Function, v: Value) -> (AffBase, i64) {
    let mut v = f.resolve(v);
    let mut off = 0i64;
    for _ in 0..32 {
        match f.value_inst_data(v) {
            Some(&InstData::Iconst { imm, .. }) => return (AffBase::Const, off.wrapping_add(imm)),
            Some(&InstData::StackAddr { slot, offset }) => return (AffBase::Slot(slot), off.wrapping_add(offset as i64)),
            Some(&InstData::SymbolAddr { sym, offset }) => return (AffBase::Sym(sym), off.wrapping_add(offset as i64)),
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
            _ => break,
        }
    }
    (AffBase::Val(v), off)
}

/// `v` without `nonnull` markers (pointer induction variables).
fn strip_nonnull(f: &Function, v: Value) -> Value {
    let mut v = f.resolve(v);
    while let Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = f.value_inst_data(v) {
        v = f.resolve(arg);
    }
    v
}

/// The loop values used outside the loop, each with the exit target (a
/// block outside the loop that one edge enters, from the loop) dominating
/// its uses there; `None` if a use has no such block. The value can then
/// reach its uses as an argument of that edge:
/// ```text
/// b (in loop): brif c, s, next        b: brif c, s(max), next
/// s: use(max)                    =>   s(m): use(m)
/// ```
/// (`for i in 1..4 { let max = max_scalar_value(i); if .. { push(start,
/// max); .. } }` in regex-syntax's `Utf8Sequences`), and every copy of the
/// body passes its own.
fn exit_values(f: &Function, cfg: &Cfg, dt: &DomTree, blocks: &[Block], in_loop: &BitSet) -> Option<Vec<(Block, Value)>> {
    let mut def = BitSet::new(f.values.len());
    let mut targets: SmallVec<[Block; 4]> = SmallVec::new();
    for &b in blocks {
        for &p in f.block_params(b) {
            def.insert(p.index());
        }
        for &i in f.block_insts(b) {
            for r in f.inst_results(i) {
                def.insert(r.index());
            }
        }
        let succs = f.successors(b);
        for &s in &succs {
            if !in_loop.contains(s.index()) && cfg.preds(s) == [b] && succs.iter().filter(|&&x| x == s).count() == 1 {
                targets.push(s);
            }
        }
    }
    let mut out: Vec<(Block, Value)> = Vec::new();
    for &u in &f.layout {
        if in_loop.contains(u.index()) {
            continue;
        }
        let mut ok = true;
        for &i in f.block_insts(u) {
            f.for_each_arg(i, |v| {
                let v = f.resolve(v);
                if def.contains(v.index()) {
                    match targets.iter().find(|&&s| dt.dominates(s, u)) {
                        Some(&s) if dt.is_reachable(u) => {
                            if !out.contains(&(s, v)) {
                                out.push((s, v));
                            }
                        }
                        _ => ok = false,
                    }
                }
            });
        }
        if !ok {
            return None;
        }
    }
    Some(out)
}

/// Passes the plan's `carried` values to their exit targets as arguments.
fn carry_exit_values(f: &mut Function, p: &Plan, dt: &DomTree) {
    for &(s, v) in &p.carried {
        let np = f.append_block_param(s, f.value_type(v));
        for &b in &p.blocks {
            let Some(t) = f.terminator(b) else { continue };
            for e in 0..num_edges(f, t) {
                if edge(f, t, e).block == s {
                    append_edge_args(f, t, e, &[v]);
                }
            }
        }
        for bi in 0..f.layout.len() {
            let u = f.layout[bi];
            if !dt.dominates(s, u) || !dt.is_reachable(u) || p.blocks.contains(&u) {
                continue;
            }
            for k in 0..f.blocks[u.index()].insts.len() {
                let i = f.blocks[u.index()].insts[k];
                let mut hit = false;
                f.for_each_arg(i, |a| hit |= f.resolve(a) == v);
                if hit {
                    crate::thread::clone_lists(f, i);
                    resolve_args(f, i);
                    f.map_args(i, |a| if a == v { np } else { a });
                }
            }
        }
    }
}

/// Whether a value defined in the loop is used outside it other than as a
/// branch argument of a loop block's exit edge.
pub(crate) fn loop_values_used_outside(f: &Function, blocks: &[Block], in_loop: &BitSet) -> bool {
    let mut def = BitSet::new(f.values.len());
    for &b in blocks {
        for &p in f.block_params(b) {
            def.insert(p.index());
        }
        for &i in f.block_insts(b) {
            for r in f.inst_results(i) {
                def.insert(r.index());
            }
        }
    }
    let mut used = false;
    for &b in &f.layout {
        if in_loop.contains(b.index()) {
            continue;
        }
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| used |= def.contains(f.resolve(v).index()));
        }
    }
    used
}

pub fn unroll(f: &mut Function, max_trips: u32, budget: usize) -> bool {
    if !may_have_loops(f) {
        return false;
    }
    let removed = remove_unreachable_blocks(f);
    let ana = crate::util::analyses_loops(f);
    let (cfg, dt, li) = (&ana.cfg, ana.dt(), ana.li());
    if li.loops.is_empty() {
        return removed;
    }
    // Pick non-overlapping loops, innermost first.
    let mut plans = Vec::new();
    let mut taken = BitSet::new(f.blocks.len());
    for l in li.loops.iter().rev() {
        if l.blocks.iter().any(|b| taken.contains(b.index())) {
            continue;
        }
        if let Some(p) = analyze(f, &cfg, &dt, &li, l, max_trips, budget) {
            for &b in &p.blocks {
                taken.insert(b.index());
            }
            plans.push(p);
        }
    }
    if plans.is_empty() {
        return removed;
    }
    // (Before any copy is made: the dominator tree is of this function.)
    for p in &plans {
        carry_exit_values(f, p, &dt);
    }
    for p in &plans {
        apply(f, p, &dt);
    }
    crate::util::resolve_aliases(f);
    remove_unreachable_blocks(f);
    true
}

fn apply(f: &mut Function, p: &Plan, dt: &DomTree) {
    let h = p.header;
    let mut in_loop = BitSet::new(f.blocks.len());
    for &b in &p.blocks {
        in_loop.insert(b.index());
    }
    // Loop blocks in RPO (defs before uses).
    let order: Vec<Block> = dt.rpo.iter().copied().filter(|b| in_loop.contains(b.index())).collect();
    let k = p.trips as usize;
    // Block copies: copies[j][b] for j in 0..=k (copy k: header only).
    let mut copies: Vec<FxHashMap<Block, Block>> = Vec::with_capacity(k + 1);
    for j in 0..=k {
        let mut m = FxHashMap::default();
        for &b in &order {
            if j == k && b != h {
                continue;
            }
            let nb = f.create_block();
            f.blocks[nb.index()].cold = f.blocks[b.index()].cold;
            m.insert(b, nb);
        }
        copies.push(m);
    }
    let mut vmaps: Vec<FxHashMap<Value, Value>> = vec![FxHashMap::default(); k + 1];
    for j in 0..=k {
        for &b in &order {
            let Some(&nb) = copies[j].get(&b) else { continue };
            let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
            for pv in params {
                let np = f.append_block_param(nb, f.value_type(pv));
                vmaps[j].insert(pv, np);
            }
        }
    }
    let ht = f.terminator(h).unwrap();
    let exit_bc = edge(f, ht, p.exit_edge);
    let stay_bc = edge(f, ht, 1 - p.exit_edge);
    for j in 0..=k {
        for &b in &order {
            let Some(&nb) = copies[j].get(&b) else { continue };
            let insts: Vec<Inst> = f.block_insts(b).to_vec();
            for i in insts {
                let d = *f.inst(i);
                if d.is_terminator() && b == h {
                    // The header's branch outcome is known in every copy:
                    // stay in the loop for copies 0..k, exit in copy k.
                    let (bc, target) = if j == k {
                        (exit_bc, exit_bc.block)
                    } else if stay_bc.block == h {
                        (stay_bc, copies[j + 1][&h])
                    } else {
                        (stay_bc, copies[j][&stay_bc.block])
                    };
                    let vals: SmallVec<[Value; 4]> = f.list(bc.args).iter().map(|&v| map_v(f, &vmaps[j], v)).collect();
                    let dest = f.block_call(target, &vals);
                    let ni = f.make_inst(InstData::Jump { dest }, &[]);
                    f.append_inst(nb, ni);
                    continue;
                }
                let tys: SmallVec<[Type; 2]> = f.inst_results(i).map(|v| f.value_type(v)).collect();
                let ni = f.make_inst(d, &tys);
                let olds: SmallVec<[Value; 2]> = f.inst_results(i).collect();
                for (r, o) in olds.iter().enumerate() {
                    let nr = f.result(ni, r);
                    vmaps[j].insert(*o, nr);
                }
                // Remap operands and successors.
                remap_inst(f, ni, &vmaps[j]);
                if d.is_terminator() {
                    let n = num_edges(f, ni);
                    for e in 0..n {
                        let bc = edge(f, ni, e);
                        let target = if bc.block == h {
                            copies[j + 1][&h]
                        } else if let Some(&c) = copies[j].get(&bc.block) {
                            c
                        } else {
                            bc.block
                        };
                        edge_mut(f, ni, e).block = target;
                    }
                }
                f.append_inst(nb, ni);
            }
        }
    }
    // Enter copy 0 instead of the loop.
    let c0 = copies[0][&h];
    for &pb in f.layout.clone().iter() {
        if in_loop.contains(pb.index()) {
            continue;
        }
        if let Some(t) = f.terminator(pb) {
            for e in 0..num_edges(f, t) {
                if edge(f, t, e).block == h {
                    edge_mut(f, t, e).block = c0;
                }
            }
        }
    }
    // Outside uses of header values now refer to the last header copy.
    let hvals: Vec<Value> = f
        .block_params(h)
        .iter()
        .copied()
        .chain(f.block_insts(h).iter().flat_map(|&i| f.inst_results(i).collect::<SmallVec<[Value; 2]>>()))
        .collect();
    for v in hvals {
        if let Some(&nv) = vmaps[k].get(&v) {
            f.replace_uses(v, nv);
        }
    }
    // Layout: copies replace the loop at the header's position.
    let mut layout = Vec::with_capacity(f.layout.len() + (k + 1) * order.len());
    for &b in &f.layout {
        if b == h {
            for j in 0..=k {
                for &ob in &order {
                    if let Some(&c) = copies[j].get(&ob) {
                        layout.push(c);
                    }
                }
            }
        } else if !in_loop.contains(b.index()) {
            layout.push(b);
        }
    }
    f.layout = layout;
}

pub(crate) fn map_v(f: &Function, m: &FxHashMap<Value, Value>, v: Value) -> Value {
    let v = f.resolve(v);
    m.get(&v).copied().unwrap_or(v)
}

/// Remaps operands (incl. branch args, which get fresh lists) of a cloned
/// instruction.
pub(crate) fn remap_inst(f: &mut Function, i: Inst, m: &FxHashMap<Value, Value>) {
    // Fresh value lists so the original instruction is untouched.
    match *f.inst(i) {
        InstData::Call { callee, args } => {
            let vals: SmallVec<[Value; 8]> = f.list(args).iter().map(|&v| map_v(f, m, v)).collect();
            let args = f.make_list(&vals);
            f.insts[i.index()] = InstData::Call { callee, args };
            return;
        }
        InstData::CallIndirect { sig, callee, args } => {
            let vals: SmallVec<[Value; 8]> = f.list(args).iter().map(|&v| map_v(f, m, v)).collect();
            let args = f.make_list(&vals);
            f.insts[i.index()] = InstData::CallIndirect { sig, callee: map_v(f, m, callee), args };
            return;
        }
        InstData::Return { args } => {
            let vals: SmallVec<[Value; 8]> = f.list(args).iter().map(|&v| map_v(f, m, v)).collect();
            let args = f.make_list(&vals);
            f.insts[i.index()] = InstData::Return { args };
            return;
        }
        InstData::Switch { arg, table } => {
            let t = f.switches[table.index()].clone();
            let mut nt = t.clone();
            for (k, (_, bc)) in t.cases.iter().enumerate() {
                let vals: SmallVec<[Value; 8]> = f.list(bc.args).iter().map(|&v| map_v(f, m, v)).collect();
                nt.cases[k].1.args = f.make_list(&vals);
            }
            let vals: SmallVec<[Value; 8]> = f.list(t.default.args).iter().map(|&v| map_v(f, m, v)).collect();
            nt.default.args = f.make_list(&vals);
            let table = f.create_switch(nt);
            f.insts[i.index()] = InstData::Switch { arg: map_v(f, m, arg), table };
            return;
        }
        _ => {}
    }
    if f.inst(i).is_terminator() {
        let n = num_edges(f, i);
        for e in 0..n {
            let bc = edge(f, i, e);
            let vals: SmallVec<[Value; 8]> = f.list(bc.args).iter().map(|&v| map_v(f, m, v)).collect();
            edge_mut(f, i, e).args = f.make_list(&vals);
        }
        if let InstData::Brif { cond, .. } = *f.inst(i) {
            let c = map_v(f, m, cond);
            if let InstData::Brif { cond, .. } = f.inst_mut(i) {
                *cond = c;
            }
        }
        return;
    }
    let args = f.inst_args(i);
    let mapped: SmallVec<[Value; 4]> = args.iter().map(|&v| map_v(f, m, v)).collect();
    let mut k = 0;
    f.map_args(i, |_| {
        let r = mapped[k];
        k += 1;
        r
    });
}
