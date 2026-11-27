//! Tail merging: blocks that end with the same instructions and the same
//! terminator (a jump or a branch to the same blocks, a return, a trap, an
//! `invoke` with the same normal and unwind destinations) share one copy
//! of those instructions.
//!
//! ```text
//! block3:  v9 = iconst.i32 2;  v10 = call @alloc(..); store v9, v10+56; ...; jump block7(v10)
//! block4:  v20 = iconst.i32 1; v21 = call @alloc(..); store v20, v21+56; ...; jump block7(v21)
//!   =>
//! block3:  v9 = iconst.i32 2;  jump block9(v9)
//! block4:  v20 = iconst.i32 1; jump block9(v20)
//! block9(v30: i32): v31 = call @alloc(..); store v30, v31+56; ...; jump block7(v31)
//! ```
//! A constructor inlined in every arm of a `match` (one boxed `Hir` per
//! assertion kind, one error value per parser failure) leaves arms that
//! differ only in a constant or an operand computed before them. The
//! common suffix of such blocks moves to a new block; each operand that
//! differs between them becomes a parameter of that block. Instructions
//! whose results are used outside their block never move, and the
//! constants of the suffix stay where they are (the new block gets its
//! own copies of the ones all agree on).
//!
//! Under `panic=unwind` the arms end with an `invoke` instead of a jump:
//! its invoking call moves with it (the shared tail holds at least that
//! call, right before the `invoke`, as the verifier wants), and the
//! arguments of both edges are operands like the others. What the tail
//! passes the unwind edge was computed before the call, as it was in each
//! arm.
//!
//! In split form (`forge_ir::unwind::split_unwind_edges`) every `invoke`
//! has a landing pad of its own, most often one that only jumps to the
//! cleanup with its exception and values computed before the call, and the
//! normal edge of a call that panics a `trap` of its own:
//!
//! ```text
//! block16: call @handle_alloc_error(v62, v63); invoke block17, unwind block19
//! block17: trap 1
//! block19: v59 = landingpad; jump block1362(v59, v61, v18)
//! ```
//! Such edges compare by what they do (the cleanup they jump to, the
//! exception's place among its arguments; the trap code), and what such a
//! pad passes besides the exception is an operand of the `invoke`. The
//! shared tail gets a pad of its own that passes the same values (from the
//! tail's parameters where they differ); the arms' pads and traps go.
use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::PassCtx;

/// Longest suffix compared (instructions, the jump included).
const MAX_TAIL: usize = 64;
/// Parameters of a shared tail, at most.
const MAX_PARAMS: usize = 5;
/// Instructions a merge must save, at least.
const MIN_SAVED: isize = 1;
/// Blocks compared with one leader, at most.
const MAX_CANDS: usize = 64;

#[inline]
fn is_konst(d: &InstData) -> bool {
    matches!(d, InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::Vconst { .. } | InstData::SymbolAddr { .. } | InstData::StackAddr { .. })
}

/// The constant behind an operand, if it is one.
fn konst(f: &Function, v: Value) -> Option<InstData> {
    let d = f.value_inst_data(v)?;
    is_konst(d).then_some(*d)
}

/// `i` with its operands blanked out (`None`: never moved).
fn shape(f: &Function, i: Inst) -> Option<InstData> {
    let mut d = *f.inst(i);
    let z = Value::new(0);
    let blank = |l: ValueList| ValueList { start: 0, len: l.len };
    match &mut d {
        InstData::Call { args, .. } => *args = blank(*args),
        InstData::CallIndirect { callee, args, .. } => {
            *callee = z;
            *args = blank(*args);
        }
        InstData::Jump { dest } => dest.args = blank(dest.args),
        InstData::Return { args } => *args = blank(*args),
        InstData::Brif { cond, then_dest, else_dest } => {
            *cond = z;
            then_dest.args = blank(then_dest.args);
            else_dest.args = blank(else_dest.args);
        }
        InstData::Invoke { normal, unwind, .. } => {
            normal.args = blank(normal.args);
            unwind.args = blank(unwind.args);
        }
        InstData::Trap { .. } => {}
        InstData::LandingPad | InstData::Switch { .. } | InstData::TlsAddr { .. } => {
            return None;
        }
        _ => crate::inline::remap_fixed(&mut d, &|_| z),
    }
    Some(d)
}

/// Where an edge of an `invoke` leads, compared by what it does.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
enum Dest {
    /// This block (its arguments are operands of the `invoke`).
    Block(Block),
    /// A block without parameters that only traps, with this code.
    Trap(TrapCode),
    /// A landing pad that only jumps on ([`pad_jump`]): where to, and a bit
    /// per argument of that jump that is the exception it landed with.
    Pad { to: Block, exc: u64 },
}

/// How an `invoke` ends its block.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
struct InvokeEnd {
    catch: bool,
    normal: Dest,
    unwind: Dest,
}

/// How a block ends: the blocks whose tails may merge end the same way.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
enum End {
    Jump(Block),
    Return,
    Brif(Block, Block),
    Trap,
    Invoke(InvokeEnd),
}

/// `b` only traps (without parameters): with what code.
fn trap_only(f: &Function, b: Block) -> Option<TrapCode> {
    match *f.block_insts(b) {
        [t] if f.block_params(b).is_empty() => match *f.inst(t) {
            InstData::Trap { code } => Some(code),
            _ => None,
        },
        _ => None,
    }
}

/// `pad` only passes on what it landed with: `e = landingpad`, `jump
/// to(..)` to another block, without parameters. Its exception and jump.
fn pad_jump(f: &Function, pad: Block) -> Option<(Value, BlockCall)> {
    let &[lp, j] = f.block_insts(pad) else { return None };
    let (InstData::LandingPad, InstData::Jump { dest }) = (*f.inst(lp), *f.inst(j)) else { return None };
    let e = f.first_result(lp);
    (f.block_params(pad).is_empty() && dest.block != pad && dest.args.len <= 64 && f.resolve(e) == e).then_some((e, dest))
}

/// How the `invoke` `t` ends its block (`None`: `t` is not one).
fn invoke_end(f: &Function, t: Inst) -> Option<InvokeEnd> {
    let InstData::Invoke { normal, unwind, catch } = *f.inst(t) else { return None };
    let normal = match trap_only(f, normal.block) {
        Some(code) if normal.args.is_empty() => Dest::Trap(code),
        _ => Dest::Block(normal.block),
    };
    let unwind = match pad_jump(f, unwind.block) {
        Some((e, dest)) => {
            let args = f.list(dest.args);
            let exc = (0..args.len()).filter(|&k| f.resolve(args[k]) == e).fold(0u64, |m, k| m | 1u64 << k);
            Dest::Pad { to: dest.block, exc }
        }
        None => Dest::Block(unwind.block),
    };
    Some(InvokeEnd { catch, normal, unwind })
}

/// The operands of `i` as tails compare them: those of an `invoke` whose
/// landing pad only jumps on ([`Dest::Pad`]) end with what that pad
/// passes, the exception aside.
fn operands(f: &Function, i: Inst) -> SmallVec<[Value; 4]> {
    let mut ops = f.inst_args(i);
    if let InstData::Invoke { unwind, .. } = *f.inst(i)
        && let Some((e, dest)) = pad_jump(f, unwind.block)
    {
        ops.extend(f.list(dest.args).iter().copied().filter(|&a| f.resolve(a) != e));
    }
    ops
}

/// The exception of the landing pad of `t`, when that pad only jumps on,
/// is used by that jump alone (the pad goes when the tails merge).
fn pad_local(f: &Function, t: Inst, ext: &[bool]) -> bool {
    match *f.inst(t) {
        InstData::Invoke { unwind, .. } => pad_jump(f, unwind.block).is_none_or(|(e, _)| !ext.get(e.index()).copied().unwrap_or(true)),
        _ => true,
    }
}

/// What the `invoke` ending `b` has of its own that goes with it, beyond
/// what the one ending `a` has, in machine instructions roughly: a landing
/// pad that only jumps on (the jump and the moves of what it passes), a
/// block that only traps.
fn own_ends(f: &Function, a: Block, b: Block) -> isize {
    let edges = |x: Block| match f.terminator(x).map(|t| *f.inst(t)) {
        Some(InstData::Invoke { normal, unwind, .. }) => Some((normal.block, unwind.block)),
        _ => None,
    };
    let (Some((na, ua)), Some((nb, ub))) = (edges(a), edges(b)) else { return 0 };
    let trap = (nb != na && trap_only(f, nb).is_some()) as isize;
    let pad = match pad_jump(f, ub) {
        Some((_, dest)) if ub != ua => 1 + dest.args.len as isize / 2,
        _ => 0,
    };
    trap + pad
}

/// How an operand of the shared tail is obtained.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Src {
    /// Result `r` of the `k`-th instruction from the end of the tail.
    Internal(u32, u32),
    /// The same value in every block.
    Shared(Value),
    /// The same constant in every block (the leader's).
    Const(Value),
    /// Differs: a parameter of the tail block.
    Param,
}

/// Matched non-constant instructions of `a` and `b` from the end (index 0:
/// the terminators), compared by shape only (invokes by [`invoke_end`]).
fn walk(f: &Function, a: Block, b: Block, ext: &[bool], out: &mut SmallVec<[(Inst, Inst); 16]>) {
    out.clear();
    let (ia, ib) = (f.block_insts(a), f.block_insts(b));
    let (mut pa, mut pb) = (ia.len(), ib.len());
    loop {
        while pa > 0 && is_konst(f.inst(ia[pa - 1])) {
            pa -= 1;
        }
        while pb > 0 && is_konst(f.inst(ib[pb - 1])) {
            pb -= 1;
        }
        if pa == 0 || pb == 0 || out.len() >= MAX_TAIL {
            return;
        }
        let (x, y) = (ia[pa - 1], ib[pb - 1]);
        // Invokes by where their edges lead, and only with pads that can go.
        let same = match (invoke_end(f, x), invoke_end(f, y)) {
            (Some(p), Some(q)) => p == q && pad_local(f, x, ext) && pad_local(f, y, ext),
            (None, None) => {
                let s = shape(f, x);
                s.is_some() && s == shape(f, y)
            }
            _ => false,
        };
        if !same {
            return;
        }
        if f.inst_results(x).any(|v| ext[v.index()]) || f.inst_results(y).any(|v| ext[v.index()]) {
            return;
        }
        // The same types (a store's width is its value's).
        if !f.inst_results(x).map(|v| f.value_type(v)).eq(f.inst_results(y).map(|v| f.value_type(v)))
            || !operands(f, x).iter().map(|&v| f.value_type(v)).eq(operands(f, y).iter().map(|&v| f.value_type(v)))
        {
            return;
        }
        out.push((x, y));
        pa -= 1;
        pb -= 1;
    }
}

/// Operand sources of the first `len` instructions of the tail shared by
/// `tails` (`tails[0]` is the leader's), or `None` if some operand is
/// computed inside one tail and not at the same place in another.
fn classify(f: &Function, tails: &[&[Inst]], len: usize) -> Option<Vec<Src>> {
    let maps: Vec<FxHashMap<Value, (u32, u32)>> = tails
        .iter()
        .map(|t| {
            let mut m = FxHashMap::default();
            for (k, &i) in t[..len].iter().enumerate() {
                for (r, v) in f.inst_results(i).enumerate() {
                    m.insert(v, (k as u32, r as u32));
                }
            }
            m
        })
        .collect();
    let mut srcs = Vec::new();
    for k in 0..len {
        let ops: Vec<SmallVec<[Value; 4]>> = tails.iter().map(|t| operands(f, t[k])).collect();
        for s in 0..ops[0].len() {
            let u = f.resolve(ops[0][s]);
            let pu = maps[0].get(&u).copied();
            let mut src = match pu {
                Some((p, r)) => Src::Internal(p, r),
                None => Src::Shared(u),
            };
            for (m, o) in ops.iter().enumerate().skip(1) {
                let v = f.resolve(o[s]);
                let pv = maps[m].get(&v).copied();
                match (pu, pv) {
                    (Some(p), Some(q)) if p == q => {}
                    (None, None) => {
                        if u != v {
                            src = match src {
                                Src::Shared(_) | Src::Const(_) if konst(f, u).is_some() && konst(f, u) == konst(f, v) => Src::Const(u),
                                _ => Src::Param,
                            };
                        }
                    }
                    _ => return None,
                }
            }
            srcs.push(src);
        }
    }
    Some(srcs)
}

/// Parameters the tail needs: one per distinct tuple of differing operands.
fn param_tuples(f: &Function, tails: &[&[Inst]], len: usize, srcs: &[Src]) -> Vec<SmallVec<[Value; 8]>> {
    let mut tuples: Vec<SmallVec<[Value; 8]>> = Vec::new();
    let mut s = 0;
    for k in 0..len {
        let ops: Vec<SmallVec<[Value; 4]>> = tails.iter().map(|t| operands(f, t[k])).collect();
        for j in 0..ops[0].len() {
            if srcs[s] == Src::Param {
                let t: SmallVec<[Value; 8]> = ops.iter().map(|o| f.resolve(o[j])).collect();
                if !tuples.contains(&t) {
                    tuples.push(t);
                }
            }
            s += 1;
        }
    }
    tuples
}

/// `b` ends in an `invoke` whose invoking call is right before it: a tail
/// of at least two instructions then moves the call with the `invoke`.
/// (Not a block where something stands between them, which only a pass in
/// progress leaves, nor one without a call, whose `invoke` is a jump.)
fn call_before_invoke(f: &Function, b: Block) -> bool {
    let insts = f.block_insts(b);
    insts.len() >= 2 && f.inst(insts[insts.len() - 2]).is_call()
}

/// Merge rounds, at most: a block left with only a jump forwards its
/// predecessors to the shared tail, and the blocks that branched to it the
/// same way can share their own tails in the next round.
const ROUNDS: usize = 3;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    if f.layout.len() < 3 {
        return false;
    }
    let mut changed = false;
    for _ in 0..ROUNDS {
        if !round(f) {
            break;
        }
        changed = true;
        if !forward(f) {
            break;
        }
    }
    changed
}

/// Branches to a block that has no parameters and holds only a jump go to
/// that jump's target directly. (A value the block passes on comes from a
/// block that dominates it, so it dominates each predecessor too.)
fn forward(f: &mut Function) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    let mut fwd: FxHashMap<Block, BlockCall> = FxHashMap::default();
    for &b in &f.layout {
        if b == entry || !f.block_params(b).is_empty() || f.block_insts(b).len() != 1 {
            continue;
        }
        let t = f.block_insts(b)[0];
        if let InstData::Jump { dest } = *f.inst(t)
            && dest.block != b
        {
            fwd.insert(b, dest);
        }
    }
    if fwd.is_empty() {
        return false;
    }
    let mut any = false;
    // Branches to a forwarded block that stay (one hop only).
    let mut refs: FxHashMap<Block, u32> = FxHashMap::default();
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        let Some(t) = f.terminator(b) else { continue };
        let simple = matches!(f.inst(t), InstData::Jump { .. } | InstData::Brif { .. }) && !fwd.contains_key(&b);
        let mut dests: SmallVec<[BlockCall; 2]> = SmallVec::new();
        f.for_each_dest(t, |bc| dests.push(*bc));
        let mut new: SmallVec<[BlockCall; 2]> = SmallVec::new();
        for bc in &dests {
            match fwd.get(&bc.block) {
                Some(&to) if simple && bc.args.is_empty() => {
                    let args: SmallVec<[Value; 8]> = f.list(to.args).iter().copied().collect();
                    new.push(f.block_call(to.block, &args));
                    any = true;
                }
                _ => {
                    if fwd.contains_key(&bc.block) {
                        *refs.entry(bc.block).or_default() += 1;
                    }
                    new.push(*bc);
                }
            }
        }
        let mut k = 0;
        f.for_each_dest_mut(t, |bc| {
            *bc = new[k];
            k += 1;
        });
    }
    if any {
        f.layout.retain(|b| !fwd.contains_key(b) || refs.get(b).copied().unwrap_or(0) > 0);
    }
    any
}

/// One round of merges.
fn round(f: &mut Function) -> bool {
    // Candidates by terminator: a jump to a block, a return, a branch to
    // two blocks, a trap (after a call that does not return), an invoke
    // by where its edges lead.
    let mut groups: FxHashMap<End, Vec<Block>> = FxHashMap::default();
    let mut keys: Vec<End> = Vec::new();
    for &b in &f.layout {
        let Some(t) = f.terminator(b) else { continue };
        let key = match *f.inst(t) {
            InstData::Jump { dest } if dest.block != b => End::Jump(dest.block),
            InstData::Return { .. } => End::Return,
            InstData::Trap { .. } => End::Trap,
            InstData::Brif { then_dest, else_dest, .. } if then_dest.block != b && else_dest.block != b => End::Brif(then_dest.block, else_dest.block),
            InstData::Invoke { normal, unwind, .. } if normal.block != b && unwind.block != b && call_before_invoke(f, b) => {
                let Some(e) = invoke_end(f, t) else { continue };
                End::Invoke(e)
            }
            _ => continue,
        };
        // A tail needs an instruction before the terminator.
        if f.block_insts(b).iter().filter(|&&i| !is_konst(f.inst(i))).count() < 2 {
            continue;
        }
        let g = groups.entry(key).or_default();
        if g.is_empty() {
            keys.push(key);
        }
        g.push(b);
    }
    if !groups.values().any(|g| g.len() >= 2) {
        return false;
    }
    // Block of every instruction in the layout, and values used outside
    // the block that defines them.
    let mut inst_block = vec![u32::MAX; f.insts.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            inst_block[i.index()] = b.0;
        }
    }
    let mut ext = vec![false; f.values.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| {
                let v = f.resolve(v);
                if let ValueDef::Result(d, _) = f.value_def(v)
                    && inst_block[d.index()] != b.0
                {
                    ext[v.index()] = true;
                }
            });
        }
    }
    let mut changed = false;
    // Landing pads or traps of the merged arms' own were left behind.
    let mut dropped = false;
    let mut pair: SmallVec<[(Inst, Inst); 16]> = SmallVec::new();
    for key in keys {
        let drops = matches!(key, End::Invoke(e) if matches!(e.normal, Dest::Trap(_)) || matches!(e.unwind, Dest::Pad { .. }));
        let mut avail = std::mem::take(groups.get_mut(&key).unwrap());
        while avail.len() >= 2 {
            let leader = avail.remove(0);
            // Match length with every other candidate.
            let mut lens: Vec<(usize, Block, Vec<Inst>)> = Vec::new();
            let mut lead_tail: Vec<Inst> = Vec::new();
            for &b in avail.iter().take(MAX_CANDS) {
                walk(f, leader, b, &ext, &mut pair);
                if pair.len() >= 2 {
                    if pair.len() > lead_tail.len() {
                        lead_tail = pair.iter().map(|p| p.0).collect();
                    }
                    lens.push((pair.len(), b, pair.iter().map(|p| p.1).collect()));
                }
            }
            if lens.is_empty() {
                continue;
            }
            lens.sort_by_key(|entry| std::cmp::Reverse(entry.0));
            // What each candidate's invoke has of its own beyond the tail.
            let ends: Vec<isize> = lens.iter().map(|l| own_ends(f, leader, l.1)).collect();
            // Best group: the candidates matching at least `lens[n-1].0`.
            type TailCandidate = (isize, usize, usize, Vec<Src>, Vec<SmallVec<[Value; 8]>>);
            let mut best: Option<TailCandidate> = None;
            for n in 1..=lens.len() {
                if n < lens.len() && lens[n].0 == lens[n - 1].0 {
                    continue;
                }
                let mut len = lens[n - 1].0;
                let tails: Vec<&[Inst]> = std::iter::once(&lead_tail[..]).chain(lens[..n].iter().map(|l| &l.2[..])).collect();
                while len >= 2 {
                    // A one-instruction tail only when it is a call (an extra
                    // jump next to it costs little).
                    if len == 2 && !f.inst(tails[0][1]).is_call() {
                        break;
                    }
                    if let Some(srcs) = classify(f, &tails, len) {
                        let tuples = param_tuples(f, &tails, len, &srcs);
                        if tuples.len() <= MAX_PARAMS {
                            // The new block's constants, and a move per member
                            // for each parameter that is not a constant
                            // everywhere (a constant is set where it was).
                            let mut consts: SmallVec<[Value; 4]> = SmallVec::new();
                            for s in &srcs {
                                if let Src::Const(u) = *s
                                    && !consts.contains(&u)
                                {
                                    consts.push(u);
                                }
                            }
                            let members = (n + 1) as isize;
                            let moves = tuples.iter().filter(|tu| tu.iter().any(|&v| konst(f, v).is_none())).count() as isize;
                            // Machine instructions, roughly: a call also sets its arguments.
                            let body: isize = tails[0][1..len]
                                .iter()
                                .map(|&i| match f.inst(i) {
                                    InstData::Call { args, .. } => 2 + args.len as isize / 2,
                                    InstData::CallIndirect { args, .. } => 3 + args.len as isize / 2,
                                    _ => 1,
                                })
                                .sum();
                            let saved = (members - 1) * body + ends[..n].iter().sum::<isize>() - consts.len() as isize - members * moves;
                            if saved >= MIN_SAVED && best.as_ref().is_none_or(|b| saved > b.0) {
                                best = Some((saved, n, len, srcs, tuples));
                            }
                            break;
                        }
                    }
                    len -= 1;
                }
            }
            let Some((_, n, len, srcs, tuples)) = best else { continue };
            let members: Vec<Block> = std::iter::once(leader).chain(lens[..n].iter().map(|l| l.1)).collect();
            let tails: Vec<Vec<Inst>> = std::iter::once(lead_tail[..len].to_vec()).chain(lens[..n].iter().map(|l| l.2[..len].to_vec())).collect();
            apply(f, &members, &tails, &srcs, &tuples, &ext);
            avail.retain(|b| !members.contains(b));
            changed = true;
            dropped |= drops;
        }
    }
    if dropped {
        crate::util::remove_unreachable_blocks(f);
    }
    changed
}

fn apply(f: &mut Function, members: &[Block], tails: &[Vec<Inst>], srcs: &[Src], tuples: &[SmallVec<[Value; 8]>], ext: &[bool]) {
    let len = tails[0].len();
    let t = f.create_block();
    f.blocks[t.index()].cold = members.iter().all(|b| f.blocks[b.index()].cold);
    let params: Vec<Value> = tuples
        .iter()
        .map(|tu| {
            let ty = f.value_type(tu[0]);
            f.append_block_param(t, ty)
        })
        .collect();
    let mut consts: Vec<Inst> = Vec::new();
    let mut const_of: FxHashMap<Value, Value> = FxHashMap::default();
    let mut body: Vec<Inst> = Vec::with_capacity(len);
    // New results by tail position.
    let mut res: Vec<SmallVec<[Value; 2]>> = vec![SmallVec::new(); len];
    // The landing pad of the tail's own, if the arms' only jumped on.
    let mut pad: Option<Block> = None;
    for k in (0..len).rev() {
        let x = tails[0][k];
        // `srcs` is ordered from the end of the tail: operands of position k.
        let start: usize = (0..k).map(|j| operands(f, tails[0][j]).len()).sum();
        let args = operands(f, x);
        let mut ops: SmallVec<[Value; 8]> = SmallVec::new();
        for j in 0..args.len() {
            let v = match srcs[start + j] {
                Src::Internal(p, r) => res[p as usize][r as usize],
                Src::Shared(u) => u,
                Src::Const(u) => match const_of.get(&u) {
                    Some(&c) => c,
                    None => {
                        let d = *f.value_inst_data(u).unwrap();
                        let ty = f.value_type(u);
                        let ci = f.make_inst(d, &[ty]);
                        let c = f.first_result(ci);
                        consts.push(ci);
                        const_of.insert(u, c);
                        c
                    }
                },
                Src::Param => {
                    let vals: SmallVec<[Value; 8]> = tails
                        .iter()
                        .map(|tl| {
                            let o = operands(f, tl[k]);
                            f.resolve(o[j])
                        })
                        .collect();
                    params[tuples.iter().position(|tu| *tu == vals).unwrap()]
                }
            };
            ops.push(v);
        }
        let mut d = *f.inst(x);
        match &mut d {
            InstData::Call { args, .. } | InstData::Return { args } => *args = f.make_list(&ops),
            InstData::CallIndirect { callee, args, .. } => {
                *callee = ops[0];
                *args = f.make_list(&ops[1..]);
            }
            InstData::Jump { dest } => dest.args = f.make_list(&ops),
            InstData::Brif { cond, then_dest, else_dest } => {
                let nt = then_dest.args.len as usize;
                *cond = ops[0];
                then_dest.args = f.make_list(&ops[1..1 + nt]);
                else_dest.args = f.make_list(&ops[1 + nt..]);
            }
            // (`inst_args` lists the normal edge's arguments first.) With
            // a normal edge that only traps, the leader's trap does for
            // all. A landing pad that only jumps on is each arm's own: the
            // tail gets one too, which passes what the arms' did (what
            // follows the edges' arguments among the operands) and its own
            // exception, the tail's call being its only unwind edge.
            InstData::Invoke { normal, unwind, .. } => {
                let nn = normal.args.len as usize;
                let nu = nn + unwind.args.len as usize;
                let jump = pad_jump(f, unwind.block);
                normal.args = f.make_list(&ops[..nn]);
                unwind.args = f.make_list(&ops[nn..nu]);
                if let Some((e, to)) = jump {
                    let p = f.create_block();
                    f.blocks[p.index()].cold = true;
                    let lp = f.make_inst(InstData::LandingPad, &[Type::PTR]);
                    let ne = f.first_result(lp);
                    let mut rest = ops[nu..].iter().copied();
                    let pass: SmallVec<[Value; 8]> = f.list(to.args).iter().map(|&a| if f.resolve(a) == e { ne } else { rest.next().unwrap() }).collect();
                    let dest = f.block_call(to.block, &pass);
                    let j = f.make_inst(InstData::Jump { dest }, &[]);
                    f.blocks[p.index()].insts = vec![lp, j];
                    *unwind = BlockCall { block: p, args: ValueList::EMPTY };
                    pad = Some(p);
                }
            }
            _ => {
                let n = std::cell::Cell::new(0usize);
                crate::inline::remap_fixed(&mut d, &|_| {
                    let i = n.get();
                    n.set(i + 1);
                    ops[i]
                });
            }
        }
        let tys: SmallVec<[Type; 2]> = f.inst_results(x).map(|v| f.value_type(v)).collect();
        let ni = f.make_inst(d, &tys);
        res[k] = f.inst_results(ni).collect();
        body.push(ni);
    }
    consts.extend(body);
    f.blocks[t.index()].insts = consts;
    // The members keep everything but the tail and jump to the new block.
    for (m, &b) in members.iter().enumerate() {
        let tail = &tails[m];
        f.blocks[b.index()].insts.retain(|i| !tail.contains(i));
        let args: SmallVec<[Value; 8]> = tuples.iter().map(|tu| tu[m]).collect();
        let dest = f.block_call(t, &args);
        let j = f.make_inst(InstData::Jump { dest }, &[]);
        f.blocks[b.index()].insts.push(j);
        // Constants only the tail used go.
        let mut used: rustc_hash::FxHashSet<Value> = Default::default();
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| {
                used.insert(f.resolve(v));
            });
        }
        let keep: Vec<Inst> = f
            .block_insts(b)
            .iter()
            .copied()
            .filter(|&i| {
                !is_konst(f.inst(i)) || {
                    let v = f.first_result(i);
                    used.contains(&v) || ext.get(v.index()).copied().unwrap_or(true)
                }
            })
            .collect();
        f.blocks[b.index()].insts = keep;
    }
    let pos = f.layout.iter().position(|&b| b == members[0]).unwrap();
    f.layout.insert(pos + 1, t);
    if let Some(p) = pad {
        f.layout.insert(pos + 2, p);
    }
}
