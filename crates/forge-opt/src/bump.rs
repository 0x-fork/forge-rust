//! What follows a pointer's increment in a loop reads through the
//! incremented value.
//!
//! ```text
//! h(p):  ...                             h(p):  ...
//! b:     n = iadd p, 64                  b:     n = iadd p, 64
//!        c = load.i32 p+60                      c = load.i32 n-4
//!        brif c, found, h(n)       =>           brif c, found, h(n)
//! found: call @visit(p)                  found: q = iadd n, -64
//!        jump h(n)                              call @visit(q)
//!                                               jump h(n)
//! ```
//! `slice::Iter::next` advances the pointer and then hands out the element
//! it pointed at: in every `for x in &v`, the old pointer is still used
//! after the new one exists. Both live at once, in two registers, and each
//! turn of the loop copies the new one into the register the header
//! expects (a `mov` on the back edge; with a third value the loop needs, a
//! store to the frame). Once the uses of `p` after `n` are expressed from
//! `n`, `p` ends where `n` begins: the increment is done in place and the
//! back edge moves nothing.
//!
//! `n` is the value an edge back to the header `h` passes for its param
//! `p` (through `nonnull`, which the frontend puts on every reference),
//! `p + c` with `c` constant. The uses of `p` that `n` dominates are
//! rewritten: the address of a load or a store takes `n` and the offset
//! less `c`; any other use takes `q = n - c`, computed once after `n` and
//! only when [`sink`](crate::sink) will move it out of the block (every
//! such use is behind one successor that only this block enters: the
//! element that was found, not the ones skipped). A use `n` does not
//! dominate that could run after it keeps `p` alive, and nothing is done.

use forge_ir::*;
use smallvec::SmallVec;

use crate::PassCtx;

/// `v` without the `nonnull` marks.
fn root(f: &Function, v: Value) -> Value {
    let mut v = f.resolve(v);
    while let Some(&InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = f.value_inst_data(v) {
        v = f.resolve(arg);
    }
    v
}

/// `n = p + c`: `(p, c)`.
fn increment(f: &Function, n: Value) -> Option<(Value, i64)> {
    let InstData::Binary { op: BinaryOp::Iadd, args: [a, b] } = *f.value_inst_data(n)? else { return None };
    match (f.iconst_value(a), f.iconst_value(b)) {
        (None, Some(c)) => Some((f.resolve(a), c)),
        (Some(c), None) => Some((f.resolve(b), c)),
        _ => None,
    }
}

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    if !crate::util::may_have_loops(f) {
        return false;
    }
    let ana = crate::util::analyses_dom(f);
    let (cfg, dt) = (&ana.cfg, ana.dt());
    // The increments passed back to a loop header for the param they are
    // an increment of: `(n, param)`.
    let mut cands: SmallVec<[(Value, Value); 4]> = SmallVec::new();
    for &h in &dt.rpo {
        if f.block_params(h).is_empty() {
            continue;
        }
        for &p in cfg.preds(h) {
            if !dt.is_reachable(p) || !dt.dominates(h, p) {
                continue;
            }
            let Some(t) = f.terminator(p) else { continue };
            f.for_each_dest(t, |bc| {
                if bc.block != h {
                    return;
                }
                for (k, &a) in f.list(bc.args).iter().enumerate() {
                    let n = f.resolve(a);
                    let Some(&param) = f.block_params(h).get(k) else { continue };
                    if f.value_type(n) == Type::I64
                        && increment(f, n).is_some_and(|(x, c)| c != 0 && root(f, x) == param)
                        && !cands.iter().any(|c| c.0 == n)
                    {
                        cands.push((n, param));
                    }
                }
            });
        }
    }
    if cands.is_empty() {
        return false;
    }
    let mut inst_block = vec![Block::INVALID; f.insts.len()];
    let mut users: Vec<SmallVec<[Inst; 2]>> = vec![SmallVec::new(); f.values.len()];
    for &b in &dt.rpo {
        for &i in f.block_insts(b) {
            inst_block[i.index()] = b;
            f.for_each_arg(i, |v| {
                let v = f.resolve(v);
                if !users[v.index()].contains(&i) {
                    users[v.index()].push(i);
                }
            });
        }
    }
    let mut changed = false;
    for &(n, param) in &cands {
        let Some(ni) = f.value_inst(n) else { continue };
        let b = inst_block[ni.index()];
        if !b.is_valid() {
            continue;
        }
        let Some((_, c)) = increment(f, n) else { continue };
        let pos_of = |f: &Function, i: Inst| f.block_insts(b).iter().position(|&x| x == i);
        let Some(npos) = pos_of(f, ni) else { continue };
        // `param` and its `nonnull` copies: the same address.
        let mut family: SmallVec<[Value; 4]> = SmallVec::new();
        family.push(param);
        let mut k = 0;
        while k < family.len() {
            for &u in &users[family[k].index()] {
                if matches!(f.inst(u), InstData::Unary { op: UnaryOp::NonNull, .. }) {
                    let r = f.first_result(u);
                    if !family.contains(&r) {
                        family.push(r);
                    }
                }
            }
            k += 1;
        }
        let in_family = |f: &Function, v: Value| family.contains(&f.resolve(v));
        // The uses `n` dominates: `(use, needs the address itself)`.
        let mut after: SmallVec<[(Inst, bool); 8]> = SmallVec::new();
        let mut ok = true;
        'uses: for &v in &family {
            for &u in &users[v.index()] {
                // (Not its definition; not a use an earlier candidate
                // of the same param already rewrote.)
                if u == ni || !f.inst_args(u).iter().any(|&a| in_family(f, a)) {
                    continue;
                }
                // (A `nonnull` copy is a member, its users are looked at;
                // left without one, it is dead.)
                if matches!(f.inst(u), InstData::Unary { op: UnaryOp::NonNull, .. }) {
                    continue;
                }
                let ub = inst_block[u.index()];
                let later = if ub == b {
                    pos_of(f, u).is_some_and(|p| p > npos)
                } else if dt.dominates(b, ub) {
                    true
                } else if dt.dominates(ub, b) {
                    // Runs before `n` (in a block every path to it crosses).
                    false
                } else {
                    // Reached from `n` or not: `p` may have to stay.
                    ok = false;
                    break 'uses;
                };
                if !later {
                    continue;
                }
                let fits = |offset: i32| (offset as i64).checked_sub(c).is_some_and(|o| i32::try_from(o).is_ok());
                let whole = match *f.inst(u) {
                    InstData::Load { addr, offset, .. } => !(in_family(f, addr) && fits(offset)),
                    InstData::Store { value, addr, offset, .. } => in_family(f, value) || !(in_family(f, addr) && fits(offset)),
                    _ => true,
                };
                if !after.iter().any(|a| a.0 == u) {
                    after.push((u, whole));
                }
            }
        }
        if !ok || after.is_empty() {
            continue;
        }
        // `q` is worth its instruction only out of this block.
        let wholes: SmallVec<[Inst; 4]> = after.iter().filter(|a| a.1).map(|a| a.0).collect();
        if !wholes.is_empty() {
            let behind = |s: Block| s != b && cfg.preds(s) == [b] && wholes.iter().all(|&u| inst_block[u.index()] != b && dt.dominates(s, inst_block[u.index()]));
            if !cfg.succs(b).iter().any(|&s| behind(s)) {
                continue;
            }
        }
        let q = if wholes.is_empty() {
            None
        } else {
            let ki = f.make_inst(InstData::Iconst { ty: Type::I64, imm: c.wrapping_neg() }, &[Type::I64]);
            let kv = f.first_result(ki);
            let qi = f.make_inst(InstData::Binary { op: BinaryOp::Iadd, args: [n, kv] }, &[Type::I64]);
            f.blocks[b.index()].insts.splice(npos + 1..npos + 1, [ki, qi]);
            inst_block.resize(f.insts.len(), b);
            Some(f.first_result(qi))
        };
        for &(u, whole) in &after {
            match &mut f.insts[u.index()] {
                InstData::Load { addr, offset, .. } | InstData::Store { addr, offset, .. } if !whole => {
                    *addr = n;
                    *offset = (*offset as i64 - c) as i32;
                }
                _ => {
                    let q = q.unwrap();
                    let fam = &family;
                    let values = &f.values;
                    let res = |mut v: Value| {
                        while let ValueDef::Alias(t) = values[v.index()].def {
                            v = t;
                        }
                        v
                    };
                    let map: SmallVec<[(Value, Value); 4]> = f.inst_args(u).iter().filter(|&&v| fam.contains(&res(v))).map(|&v| (v, q)).collect();
                    f.map_args(u, |v| map.iter().find(|m| m.0 == v).map_or(v, |m| m.1));
                }
            }
        }
        changed = true;
    }
    changed
}
