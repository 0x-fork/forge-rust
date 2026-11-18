//! CFG simplification.
//!
//! * folds `brif`/`switch` on constants, `brif` with identical targets,
//!   `switch` with 0/1 distinct case targets, drops impossible switch cases;
//! * removes unreachable blocks;
//! * threads edges through empty forwarding blocks (`block: jump other(args)`);
//! * duplicates tiny `return`/`trap`-only blocks into their jump predecessors;
//! * merges a block into its single predecessor when that predecessor ends
//!   in an unconditional jump;
//! * removes trivial block parameters (all incoming args are the same value or
//!   the parameter itself).
//!
//! Every step is linear in the function size; the outer loop is bounded.

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;
use crate::util::*;

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let c = simplify_invokes(f, cx);
    simplify(f) | c
}

/// A cleanup that ends by resuming into a landing pad of its own function
/// (what inlining leaves of a callee's `_Unwind_Resume` under an invoking
/// call: `call @_Unwind_Resume(e)`, `invoke .., unwind pad`) jumps to what
/// that pad does, with its exception: the pad is `landingpad`, `jump
/// body(..)` (split that way when it is not), and the cleanup ends in
/// `jump body(..)` with `e` in place of the pad's exception. One call, its
/// entry in the call-site table and a trip through the unwinder less per
/// level of inlined cleanups. This also forwards into catch handlers:
/// resuming a caught exception through the unwinder would enter the same
/// cleanup again instead of reaching the handler in this frame.
///
/// A pass of the late pipeline only (`chain_resumes`): a body is judged
/// for inlining with its `_Unwind_Resume` calls. Without them the bodies
/// that hold inlined cleanups look smaller and more of them are copied
/// (carnet's server: +3% of `__text`, where the bench loses 0.4%).
pub fn chain_resumes(f: &mut Function, cx: &PassCtx) -> bool {
    if !cx.decls.unwind {
        return false;
    }
    // (block, the exception it resumes with, the pad)
    let mut sites: SmallVec<[(Block, Value, BlockCall); 8]> = SmallVec::new();
    for &b in &f.layout {
        let insts = f.block_insts(b);
        let n = insts.len();
        if n < 2 {
            continue;
        }
        let InstData::Invoke { unwind, .. } = f.insts[insts[n - 1].index()] else { continue };
        let InstData::Call { callee, args } = f.insts[insts[n - 2].index()] else { continue };
        if cx.decls.func(callee).name != "_Unwind_Resume" {
            continue;
        }
        let &[e] = f.list(args) else { continue };
        let pad = unwind.block;
        if pad == b {
            continue;
        }
        if !f.block_insts(pad).iter().any(|&i| matches!(f.insts[i.index()], InstData::LandingPad)) {
            continue;
        }
        sites.push((b, e, unwind));
    }
    if sites.is_empty() {
        return false;
    }
    let mut split = false;
    for k in 0..sites.len() {
        let (b, e, unwind) = sites[k];
        let pad = unwind.block;
        let lp = *f.block_insts(pad).iter().find(|&&i| matches!(f.inst(i), InstData::LandingPad)).unwrap();
        // Already `landingpad`, `jump body(..)`, the exception used by
        // that jump only (not by what the pad dominates).
        let shaped = match *f.block_insts(pad) {
            [first, j] => {
                let mut vals = f.block_params(pad).to_vec();
                vals.push(f.first_result(lp));
                first == lp && matches!(f.insts[j.index()], InstData::Jump { .. })
                    && !f.layout_insts().any(|(_, i)| {
                        let mut used = false;
                        if i != j {
                            f.for_each_arg(i, |a| used |= vals.contains(&f.resolve(a)));
                        }
                        used
                    })
            }
            _ => false,
        };
        if !shaped {
            // pad: v = landingpad; rest   =>   pad: v2 = landingpad; jump body(v2)
            //                                  body(p): rest, with p for v
            let v = f.first_result(lp);
            // Scheduling can put instructions before the landingpad.
            // They belong to the shared body too, and its old parameters
            // must remain available when a resume bypasses the pad.
            let rest: Vec<Inst> = f.block_insts(pad).iter().copied().filter(|&i| i != lp).collect();
            let body = f.create_block();
            f.blocks[body.index()].cold = true;
            let params = std::mem::take(&mut f.blocks[pad.index()].params);
            let mut args = SmallVec::<[Value; 8]>::new();
            for (k, &pv) in params.iter().enumerate() {
                f.values[pv.index()].def = ValueDef::Param(body, k as u16);
                args.push(f.append_block_param(pad, f.value_type(pv)));
            }
            f.blocks[body.index()].params = params;
            let p = f.append_block_param(body, Type::PTR);
            f.blocks[body.index()].insts = rest.into_iter().collect();
            f.replace_uses(v, p);
            let nlp = f.make_inst(InstData::LandingPad, &[Type::PTR]);
            let nv = f.first_result(nlp);
            args.push(nv);
            let dest = f.block_call(body, &args);
            let j = f.make_inst(InstData::Jump { dest }, &[]);
            f.blocks[pad.index()].insts = [nlp, j].into_iter().collect();
            let at = f.layout.iter().position(|&x| x == pad).unwrap();
            f.layout.insert(at + 1, body);
            split = true;
            // A pad that resumes into another one: its resume moved.
            for s in sites[k + 1..].iter_mut().filter(|s| s.0 == pad) {
                s.0 = body;
            }
        }
        let &[lp, j] = f.block_insts(pad) else { unreachable!() };
        let InstData::Jump { dest } = f.insts[j.index()] else { unreachable!() };
        let v = f.first_result(lp);
        let e = f.resolve(e);
        let args: SmallVec<[Value; 8]> = f.list(dest.args).iter().map(|&a| {
            let a = f.resolve(a);
            if a == v {
                e
            } else if let Some(k) = f.block_params(pad).iter().position(|&p| p == a) {
                f.resolve(f.list(unwind.args)[k])
            } else {
                a
            }
        }).collect();
        let dest = f.block_call(dest.block, &args);
        let jump = f.make_inst(InstData::Jump { dest }, &[]);
        let insts = &mut f.blocks[b.index()].insts;
        insts.truncate(insts.len() - 2);
        insts.push(jump);
        // Still cleanup code, as the call of `_Unwind_Resume` (cold) said.
        f.blocks[b.index()].cold = true;
    }
    if split {
        crate::util::resolve_aliases(f);
    }
    true
}

/// An `invoke` whose call cannot unwind is a jump to its normal edge, and
/// so is one whose landing pad only resumes (the cleanup it led to is
/// gone: what it dropped was moved out, forwarded or never built). The
/// unwinder then goes through the frame as it does for a plain call.
pub fn simplify_invokes(f: &mut Function, cx: &PassCtx) -> bool {
    let mut changed = false;
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let Some(t) = f.terminator(b) else { continue };
        let InstData::Invoke { normal, unwind, catch } = f.insts[t.index()] else { continue };
        if f.invoking_call(b).is_some_and(|c| !cx.call_may_unwind(f, c)) || (!catch && only_resumes(f, cx.decls, unwind.block)) {
            f.insts[t.index()] = InstData::Jump { dest: normal };
            changed = true;
        }
    }
    changed
}

/// Is `pad` a landing pad that does nothing but resume the unwinding with
/// the exception it got: `landingpad`, `call @_Unwind_Resume(it)`, `trap`,
/// the last two possibly in a block of their own that it jumps to?
fn only_resumes(f: &Function, decls: &ModuleDecls, pad: Block) -> bool {
    let resume_of = |i: Inst| match *f.inst(i) {
        InstData::Call { callee, args } if decls.func(callee).name == "_Unwind_Resume" => match f.list(args) {
            &[e] => Some(f.resolve(e)),
            _ => None,
        },
        _ => None,
    };
    let is_trap = |i: Inst| matches!(f.inst(i), InstData::Trap { .. });
    let insts = f.block_insts(pad);
    let Some(&first) = insts.first() else { return false };
    if !matches!(f.inst(first), InstData::LandingPad) {
        return false;
    }
    let exc = f.resolve(f.first_result(first));
    match *insts {
        [_, call, trap] => resume_of(call) == Some(exc) && is_trap(trap),
        [_, jump] => {
            let InstData::Jump { dest } = *f.inst(jump) else { return false };
            let &[call, trap] = f.block_insts(dest.block) else { return false };
            let Some(e) = resume_of(call) else { return false };
            if !is_trap(trap) {
                return false;
            }
            // The exception of this pad, directly or as the argument of
            // the block's parameter.
            e == exc
                || f.block_params(dest.block).iter().position(|&p| p == e).is_some_and(|k| f.list(dest.args).get(k).is_some_and(|&a| f.resolve(a) == exc))
        }
        _ => false,
    }
}

pub fn simplify(f: &mut Function) -> bool {
    let mut changed = false;
    let mut replaced = false;
    let mut round_changed = false;
    for _ in 0..6 {
        round_changed = fold_branches(f) | thread_and_merge(f, &mut replaced);
        if !round_changed {
            break;
        }
        changed = true;
    }
    if remove_trivial_params(f) {
        changed = true;
        replaced = true;
    }
    // At the iteration limit the last round may have stranded blocks.
    if round_changed {
        remove_unreachable_blocks(f);
    }
    if replaced {
        crate::util::resolve_aliases(f);
    }
    changed
}

fn same_args(f: &Function, a: &BlockCall, b: &BlockCall) -> bool {
    a.block == b.block && {
        let (x, y) = (f.list(a.args), f.list(b.args));
        x.len() == y.len() && x.iter().zip(y).all(|(&p, &q)| f.resolve(p) == f.resolve(q))
    }
}

/// The outcome of a comparison of two constants, one of them possibly
/// truncated: what duplicating a block's test into a predecessor that
/// passes a constant leaves, after the last `instcombine`.
fn const_icmp(f: &Function, v: Value) -> Option<bool> {
    let int = |v: Value| match *f.value_inst_data(v)? {
        InstData::Unary { op: UnaryOp::Trunc, ty, arg } => iconst_of(f, arg).map(|(_, c)| (ty, mask(ty, c))),
        _ => iconst_of(f, v),
    };
    let &InstData::Icmp { cc, args } = f.value_inst_data(v)? else { return None };
    let (ty, a) = int(args[0])?;
    let (_, b) = int(args[1])?;
    Some(crate::fold::icmp(cc, ty, a, b))
}

/// Folds terminators whose outcome is known.
pub fn fold_branches(f: &mut Function) -> bool {
    let mut changed = false;
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let Some(t) = f.terminator(b) else { continue };
        match f.insts[t.index()] {
            // No call left in the block: nothing unwinds.
            InstData::Invoke { normal, .. } if !f.block_insts(b).iter().any(|&i| f.inst(i).is_call()) => {
                f.insts[t.index()] = InstData::Jump { dest: normal };
                changed = true;
            }
            InstData::Brif { cond, then_dest, else_dest } => {
                if let Some(taken) = iconst_of(f, cond).map(|(ty, c)| mask(ty, c) != 0).or_else(|| const_icmp(f, cond)) {
                    let dest = if taken { then_dest } else { else_dest };
                    f.insts[t.index()] = InstData::Jump { dest };
                    changed = true;
                } else if same_args(f, &then_dest, &else_dest) {
                    f.insts[t.index()] = InstData::Jump { dest: then_dest };
                    changed = true;
                }
            }
            InstData::Switch { arg, table } => {
                let ty = f.value_type(arg);
                if let Some((_, c)) = iconst_of(f, arg) {
                    let tb = &f.switches[table.index()];
                    let dest = tb.cases.iter().find(|(v, _)| *v as u128 == c).map_or(tb.default, |(_, bc)| *bc);
                    f.insts[t.index()] = InstData::Jump { dest };
                    changed = true;
                    continue;
                }
                // Drop cases that can never match or that behave like the default.
                let default = f.switches[table.index()].default;
                let cases = std::mem::take(&mut f.switches[table.index()].cases);
                let n0 = cases.len();
                let kept: Vec<(u64, BlockCall)> = cases
                    .into_iter()
                    .filter(|&(v, ref bc)| (v as u128) <= mask(ty, u128::MAX) && !same_args(f, bc, &default))
                    .collect();
                changed |= kept.len() != n0;
                f.switches[table.index()].cases = kept;
                let tb = &f.switches[table.index()];
                if tb.cases.is_empty() {
                    f.insts[t.index()] = InstData::Jump { dest: tb.default };
                    changed = true;
                } else if tb.cases.iter().all(|(_, bc)| same_args(f, bc, &tb.cases[0].1)) && tb.cases.len() == 1 {
                    // One case: brif (arg == v), case, default
                    let (v, case_bc) = tb.cases[0];
                    if let Some((ci, cv)) = make_const(f, ty, v as u128) {
                        let (cmp_i, cmp) = make1(f, InstData::Icmp { cc: IntCC::Eq, args: [arg, cv] }, Type::I8);
                        let insts = &mut f.blocks[b.index()].insts;
                        let pos = insts.len() - 1;
                        insts.insert(pos, ci);
                        insts.insert(pos + 1, cmp_i);
                        f.insts[t.index()] = InstData::Brif { cond: cmp, then_dest: case_bc, else_dest: default };
                        changed = true;
                    }
                }
            }
            _ => {}
        }
    }
    changed
}

/// Is `b` a forwarding block: only `jump c(args)` with `c != b`, and its
/// params are used nowhere else?
fn forward_target(f: &Function, b: Block, uses: &mut Option<Vec<u32>>) -> Option<BlockCall> {
    let insts = f.block_insts(b);
    if insts.len() != 1 {
        return None;
    }
    match f.insts[insts[0].index()] {
        InstData::Jump { dest } if dest.block != b => {
            let args = f.list(dest.args);
            if f.block_params(b).is_empty() {
                return Some(dest);
            }
            let uses = uses.get_or_insert_with(|| use_counts(f));
            for &p in f.block_params(b) {
                let local = args.iter().filter(|&&a| f.resolve(a) == p).count() as u32;
                if uses[p.index()] != local {
                    return None;
                }
            }
            Some(dest)
        }
        _ => None,
    }
}

/// Substitutes `b`'s params by `args` in `vals`.
fn subst_params(f: &Function, b: Block, args: &[Value], vals: &[Value], out: &mut SmallVec<[Value; 8]>) {
    out.clear();
    let params = f.block_params(b);
    for &v in vals {
        let v = f.resolve(v);
        match f.values[v.index()].def {
            ValueDef::Param(pb, i) if pb == b && params.get(i as usize) == Some(&v) => out.push(args[i as usize]),
            _ => out.push(v),
        }
    }
}

/// Count incoming edges while dropping blocks unreachable from the entry.
fn reachable_predecessor_counts(f: &mut Function, entry: Block) -> (Vec<u32>, bool) {
    let mut npreds = vec![0; f.blocks.len()];
    let mut stack = SmallVec::<[Block; 32]>::new();
    stack.push(entry);
    // An extra predecessor marks the entry as visited, including on backedges.
    npreds[entry.index()] = 1;
    let mut reachable = 0;
    let mut has_forwarder = false;
    while let Some(b) = stack.pop() {
        reachable += 1;
        if let Some(t) = f.terminator(b) {
            has_forwarder |= f.block_insts(b).len() == 1 && matches!(f.inst(t), InstData::Jump { .. });
            f.for_each_dest(t, |bc| {
                let n = &mut npreds[bc.block.index()];
                if *n == 0 {
                    stack.push(bc.block);
                }
                *n += 1;
            });
        }
    }
    if reachable != f.layout.len() {
        f.layout.retain(|b| npreds[b.index()] != 0);
    }
    npreds[entry.index()] -= 1;
    (npreds, has_forwarder)
}

fn thread_and_merge(f: &mut Function, replaced: &mut bool) -> bool {
    let before = f.layout.len();
    if before <= 1 {
        return false;
    }
    let entry = f.layout[0];
    let (mut npreds, has_forwarder) = reachable_predecessor_counts(f, entry);
    let mut changed = f.layout.len() != before;
    let mut buf: SmallVec<[Value; 8]> = SmallVec::new();
    let mut args_buf: SmallVec<[Value; 8]> = SmallVec::new();
    let mut uses: Option<Vec<u32>> = None;

    // 1. Thread edges through forwarding blocks and duplicate return/trap blocks.
    for bi in 0..f.layout.len() {
        let p = f.layout[bi];
        let Some(t) = f.terminator(p) else { continue };
        // Rewriting an edge or duplicating a return/trap cannot create a forwarding block.
        let n = if has_forwarder { num_edges(f, t) } else { 0 };
        for e in 0..n {
            let mut hops = 0;
            loop {
                let bc = edge(f, t, e);
                if bc.block == entry || bc.block == p || hops > 8 {
                    break;
                }
                let Some(fwd) = forward_target(f, bc.block, &mut uses) else { break };
                if fwd.block == bc.block || fwd.block == entry {
                    break;
                }
                hops += 1;
                args_buf.clear();
                args_buf.extend(f.list(bc.args).iter().copied());
                subst_params(f, bc.block, &args_buf, f.list(fwd.args), &mut buf);
                let l = f.make_list(&buf);
                npreds[bc.block.index()] -= 1;
                npreds[fwd.block.index()] += 1;
                *edge_mut(f, t, e) = BlockCall { block: fwd.block, args: l };
                changed = true;
            }
        }
        // Jump to a block that only returns / traps: duplicate it.
        if let InstData::Jump { dest } = f.insts[t.index()] {
            let d = dest.block;
            if d != p && npreds[d.index()] > 1 && f.block_insts(d).len() == 1 {
                let di = f.block_insts(d)[0];
                match f.insts[di.index()] {
                    InstData::Return { args } => {
                        args_buf.clear();
                        args_buf.extend(f.list(dest.args).iter().copied());
                        subst_params(f, d, &args_buf, f.list(args), &mut buf);
                        let l = f.make_list(&buf);
                        f.insts[t.index()] = InstData::Return { args: l };
                        npreds[d.index()] -= 1;
                        changed = true;
                    }
                    InstData::Trap { code } => {
                        f.insts[t.index()] = InstData::Trap { code };
                        npreds[d.index()] -= 1;
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
    }

    // 2. Merge blocks into their single predecessor.
    let mut removed = BitSet::new(f.blocks.len());
    for bi in 0..f.layout.len() {
        let p = f.layout[bi];
        if removed.contains(p.index()) {
            continue;
        }
        loop {
            let Some(t) = f.terminator(p) else { break };
            let InstData::Jump { dest } = f.insts[t.index()] else { break };
            let b = dest.block;
            if b == p || b == entry || npreds[b.index()] != 1 || removed.contains(b.index()) {
                break;
            }
            // An `invoke` applies to the last call of its block: `b` must
            // bring its own (else a call of `p` would get the unwind edge).
            if matches!(f.terminator(b).map(|t| &f.insts[t.index()]), Some(InstData::Invoke { .. })) && f.invoking_call(b).is_none() {
                break;
            }
            // Replace b's params by the jump args.
            let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
            let args: SmallVec<[Value; 4]> = SmallVec::from_slice(f.list(dest.args));
            for (&pv, &a) in params.iter().zip(&args) {
                f.replace_uses(pv, a);
                *replaced = true;
            }
            f.blocks[b.index()].params.clear();
            let moved = std::mem::take(&mut f.blocks[b.index()].insts);
            let pinsts = &mut f.blocks[p.index()].insts;
            pinsts.pop();
            pinsts.extend(moved);
            removed.insert(b.index());
            changed = true;
        }
    }
    if !removed.is_empty() {
        f.layout.retain(|b| !removed.contains(b.index()));
    }
    changed
}

/// Removes block params whose incoming values are all identical (ignoring
/// the param itself), and params that duplicate another param of their
/// block. Iterates to a fixpoint (bounded).
pub fn remove_trivial_params(f: &mut Function) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    // Nothing to look at without a block param outside the entry.
    if !f.layout.iter().any(|&b| b != entry && !f.blocks[b.index()].params.is_empty()) {
        return false;
    }
    let mut changed = false;
    for _ in 0..8 {
        let incoming = incoming_edges(f);
        let mut any = false;
        for bi in 0..f.layout.len() {
            let b = f.layout[bi];
            if b == entry || f.blocks[b.index()].params.is_empty() {
                continue;
            }
            let inc = &incoming[b.index()];
            if inc.is_empty() {
                continue;
            }
            let params: SmallVec<[Value; 4]> = SmallVec::from_slice(f.block_params(b));
            let mut keep: SmallVec<[bool; 8]> = SmallVec::from_elem(true, params.len());
            for (pi, &p) in params.iter().enumerate() {
                let mut same: Option<Value> = None;
                let mut trivial = true;
                for &(t, e) in inc.iter() {
                    let bc = edge(f, t, e as usize);
                    let a = f.resolve(f.list(bc.args)[pi]);
                    if a == p || Some(a) == same {
                        continue;
                    }
                    if same.is_some() {
                        trivial = false;
                        break;
                    }
                    same = Some(a);
                }
                if trivial {
                    if let Some(s) = same {
                        f.replace_uses(p, s);
                        keep[pi] = false;
                    }
                }
            }
            // Two params fed the same value on every edge are one (a slot
            // promoted next to the param that already carried its contents).
            if params.len() >= 2 && params.len() <= 32 {
                for j in 1..params.len() {
                    if !keep[j] {
                        continue;
                    }
                    for i in 0..j {
                        if !keep[i] {
                            continue;
                        }
                        let same = inc.iter().all(|&(t, e)| {
                            let l = f.list(edge(f, t, e as usize).args);
                            let (x, y) = (f.resolve(l[i]), f.resolve(l[j]));
                            x == y || (x == params[i] && y == params[j])
                        });
                        if same && f.value_type(params[i]) == f.value_type(params[j]) {
                            f.replace_uses(params[j], params[i]);
                            keep[j] = false;
                            break;
                        }
                    }
                }
            }
            if keep.iter().any(|k| !k) {
                remove_block_params(f, b, &keep, inc);
                any = true;
            }
        }
        changed |= any;
        if !any {
            break;
        }
    }
    changed
}

/// The longest block [`merge_ends`] compares.
const MERGE_ENDS_MAX: usize = 12;

/// Blocks that end a path the same way are one block.
///
/// ```text
/// block7:  v9 = iconst 1; call @handle_error(v9, v4); trap 1
/// block12: v31 = iconst 1; call @handle_error(v31, v4); trap 1    => block7
/// ```
/// A callee inlined at several places brings its failure paths with it
/// each time: the same `handle_error`, `panic_bounds_check` or
/// `unwrap_failed` call with the same operands, once per copy (a quarter
/// of the calls of noreturn functions in regex-automata). A block without
/// parameters that only holds constants and direct calls and ends in a
/// `trap` defines nothing that is used elsewhere; when another one has
/// the same instructions with the same operands (the same value, or the
/// same constant), every branch to it goes to the first instead.
///
/// So do the blocks whose last call may unwind, when they leave it the
/// same way: an `invoke` into a block that only traps, without arguments,
/// whose landing pads are one block or go on the same way (each only
/// jumps to the same cleanup with the same values, its own exception
/// aside). Where locals are live, the panics of an inlined callee all
/// run one cleanup of the caller. Such a block has successors: it only
/// goes when nothing it defines is used elsewhere.
pub fn merge_ends(f: &mut Function, _cx: &PassCtx) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    // `b` only traps.
    fn only_traps(f: &Function, b: Block) -> Option<&InstData> {
        match f.block_insts(b) {
            &[t] if f.block_params(b).is_empty() && matches!(f.inst(t), InstData::Trap { .. }) => Some(f.inst(t)),
            _ => None,
        }
    }
    // The landing pad of an end that unwinds.
    fn end_pad(f: &Function, t: Inst) -> Option<Block> {
        match *f.inst(t) {
            InstData::Invoke { normal, unwind, .. }
                if normal.args.len == 0 && unwind.args.len == 0 && normal.block != unwind.block && only_traps(f, normal.block).is_some() =>
            {
                Some(unwind.block)
            }
            _ => None,
        }
    }
    // Where a pad that only jumps goes, and with what (`None`: the
    // exception it landed with).
    fn pad_jump(f: &Function, pad: Block) -> Option<(Block, SmallVec<[Option<Value>; 4]>)> {
        let &[lp, j] = f.block_insts(pad) else { return None };
        let (InstData::LandingPad, InstData::Jump { dest }) = (f.inst(lp), f.inst(j)) else { return None };
        if !f.block_params(pad).is_empty() || dest.block == pad {
            return None;
        }
        let args = f.list(dest.args).iter().map(|&v| f.resolve(v)).map(|v| (!f.inst_results(lp).any(|r| r == v)).then_some(v)).collect();
        Some((dest.block, args))
    }
    fn same_end(f: &Function, a: Inst, b: Inst) -> bool {
        match (*f.inst(a), *f.inst(b)) {
            (InstData::Invoke { normal: n1, unwind: u1, catch: c1 }, InstData::Invoke { normal: n2, unwind: u2, catch: c2 }) => {
                c1 == c2
                    && end_pad(f, a).is_some()
                    && end_pad(f, b).is_some()
                    && only_traps(f, n1.block) == only_traps(f, n2.block)
                    && (u1.block == u2.block || pad_jump(f, u1.block).is_some_and(|x| pad_jump(f, u2.block) == Some(x)))
            }
            (x, y) => x == y,
        }
    }
    // The constant behind an operand, if it is one.
    fn konst(f: &Function, v: Value) -> Option<InstData> {
        match f.value_inst_data(v) {
            Some(d @ (InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::SymbolAddr { .. })) => Some(*d),
            _ => None,
        }
    }
    fn same_value(f: &Function, a: Value, b: Value) -> bool {
        let (a, b) = (f.resolve(a), f.resolve(b));
        a == b || konst(f, a).is_some_and(|x| konst(f, b) == Some(x))
    }
    // The calls (the constants in between are only their operands).
    fn calls(f: &Function, b: Block) -> impl Iterator<Item = (FuncId, ValueList)> + '_ {
        f.block_insts(b).iter().filter_map(move |&i| match *f.inst(i) {
            InstData::Call { callee, args } => Some((callee, args)),
            _ => None,
        })
    }
    fn same_block(f: &Function, a: Block, b: Block) -> bool {
        let same_call = |(c, p): (FuncId, ValueList), (d, q): (FuncId, ValueList)| {
            let (p, q) = (f.list(p), f.list(q));
            c == d && p.len() == q.len() && p.iter().zip(q).all(|(&u, &v)| same_value(f, u, v))
        };
        f.terminator(a).zip(f.terminator(b)).is_some_and(|(s, t)| same_end(f, s, t)) && calls(f, a).zip(calls(f, b)).all(|(x, y)| same_call(x, y))
    }
    let mut seen: rustc_hash::FxHashMap<(u32, u32), SmallVec<[Block; 2]>> = Default::default();
    let mut to: Vec<(Block, Block)> = Vec::new();
    // Some candidate unwinds.
    let mut unwinds = false;
    for &b in &f.layout {
        let insts = f.block_insts(b);
        if b == entry || insts.len() < 2 || insts.len() > MERGE_ENDS_MAX || !f.block_params(b).is_empty() {
            continue;
        }
        let Some((&t, body)) = insts.split_last() else { continue };
        let mut key = match end_pad(f, t) {
            Some(pad) => {
                unwinds = true;
                // (Pads that go on the same way meet in one list.)
                1 + pad_jump(f, pad).map_or(pad.0, |(to, _)| to.0)
            }
            None if matches!(f.inst(t), InstData::Trap { .. }) => 0,
            None => continue,
        };
        let mut calls = 0u32;
        let ok = body.iter().all(|&i| match f.inst(i) {
            InstData::Call { callee, .. } => {
                key = key.wrapping_mul(31).wrapping_add(callee.index() as u32);
                calls += 1;
                true
            }
            InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::SymbolAddr { .. } => true,
            _ => false,
        });
        if !ok || calls == 0 {
            continue;
        }
        let list = seen.entry((key, calls)).or_default();
        match list.iter().find(|&&a| same_block(f, a, b)) {
            Some(&a) => to.push((b, a)),
            None => list.push(b),
        }
    }
    // A block that unwinds has successors, which may use what it defines
    // (they do not when they are also reached from the block it would
    // merge into, but that is not looked at): it stays if anything does.
    if unwinds && to.iter().any(|&(b, _)| f.terminator(b).is_some_and(|t| end_pad(f, t).is_some())) {
        let mut going = vec![false; f.blocks.len()];
        let mut def_in = vec![u32::MAX; f.values.len()];
        for &(b, _) in &to {
            if f.terminator(b).is_some_and(|t| end_pad(f, t).is_some()) {
                going[b.index()] = true;
                for &i in f.block_insts(b) {
                    for v in f.inst_results(i) {
                        def_in[v.index()] = b.0;
                    }
                }
            }
        }
        let mut stays = vec![false; f.blocks.len()];
        for &b in &f.layout {
            for &i in f.block_insts(b) {
                for v in f.inst_args(i) {
                    let d = def_in[f.resolve(v).index()];
                    if d != u32::MAX && d != b.0 {
                        stays[d as usize] = true;
                    }
                }
            }
        }
        to.retain(|&(b, _)| !(going[b.index()] && stays[b.index()]));
    }
    if to.is_empty() {
        return false;
    }
    let mut map: Vec<Block> = (0..f.blocks.len()).map(Block::new).collect();
    let mut kept: SmallVec<[Block; 8]> = SmallVec::new();
    for &(b, a) in &to {
        map[b.index()] = a;
        if !kept.contains(&a) {
            kept.push(a);
        }
    }
    // The constants of a kept block come with it: the one it used may not
    // be available on the paths that now lead to it.
    for &a in &kept {
        let mut own: SmallVec<[(Value, Value); 4]> = SmallVec::new();
        for k in 0..f.block_insts(a).len() {
            let i = f.block_insts(a)[k];
            if let Some(&InstData::Iconst { .. } | &InstData::Fconst { .. } | &InstData::SymbolAddr { .. }) = f.insts.get(i.index()) {
                let v = f.first_result(i);
                own.push((v, v));
            }
        }
        let mut k = 0;
        while k < f.block_insts(a).len() {
            let i = f.block_insts(a)[k];
            k += 1;
            let InstData::Call { callee, args } = *f.inst(i) else { continue };
            let mut list: SmallVec<[Value; 8]> = f.list(args).iter().map(|&v| f.resolve(v)).collect();
            let mut changed = false;
            for v in list.iter_mut() {
                let Some(d) = konst(f, *v) else { continue };
                let new = match own.iter().find(|&&(o, _)| o == *v) {
                    Some(&(_, n)) => n,
                    None => {
                        let ty = f.value_type(*v);
                        let ni = f.make_inst(d, &[ty]);
                        let n = f.first_result(ni);
                        f.blocks[a.index()].insts.insert(0, ni);
                        k += 1;
                        own.push((*v, n));
                        own.push((n, n));
                        n
                    }
                };
                if new != *v {
                    *v = new;
                    changed = true;
                }
            }
            if changed {
                let args = f.make_list(&list);
                f.insts[i.index()] = InstData::Call { callee, args };
            }
        }
    }
    for bi in 0..f.layout.len() {
        let p = f.layout[bi];
        if let Some(t) = f.terminator(p) {
            f.for_each_dest_mut(t, |bc| bc.block = map[bc.block.index()]);
        }
    }
    f.layout.retain(|b| map[b.index()] == *b);
    if unwinds {
        // The blocks that only trap after the calls that went, and their
        // pads.
        crate::util::remove_unreachable_blocks(f);
    }
    true
}
