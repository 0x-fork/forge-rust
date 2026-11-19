//! Interprocedural constant propagation: when every call of a local
//! function whose address is never taken passes the same integer constant
//! for a parameter, the body uses that constant instead (the callers still
//! pass it). Run between inlining and the late pipeline, which folds what
//! the constant decides. Only for whole programs
//! ([`ModuleDecls::whole_program`](forge_ir::ModuleDecls)), where most
//! functions are local: on synbench's crates alone it changed nothing but
//! code placement (and measured slower).

use forge_ir::{InstData, Linkage, Module, Symbol, Type};

#[derive(Clone, Copy, PartialEq)]
enum Arg {
    Unseen,
    Const(Type, i64),
    Varies,
}

/// Returns the number of parameters replaced.
pub fn propagate_constant_args(m: &mut Module) -> usize {
    propagate_with(m, |_| {})
}

pub(crate) fn propagate_with(m: &mut Module, mut specialized: impl FnMut(usize)) -> usize {
    let nf = m.decls.funcs.len();
    m.bodies.resize_with(nf, || None);
    let mut cand: Vec<Option<Vec<Arg>>> = (0..nf)
        .map(|i| {
            let d = &m.decls.funcs[i];
            (d.linkage == Linkage::Local && m.bodies[i].is_some() && d.sig.variadic_from.is_none())
                .then(|| vec![Arg::Unseen; d.sig.params.len()])
        })
        .collect();
    for d in &m.decls.datas {
        for r in &d.relocs {
            if let Symbol::Func(g) = r.target {
                cand[g.index()] = None;
            }
        }
    }
    if let Some(p) = m.decls.personality {
        cand[p.index()] = None;
    }
    for b in m.bodies.iter().flatten() {
        for (_, i) in b.layout_insts() {
            match *b.inst(i) {
                InstData::SymbolAddr { sym: Symbol::Func(g), .. } => cand[g.index()] = None,
                InstData::Call { callee, args } => {
                    let Some(st) = cand[callee.index()].as_mut() else { continue };
                    let a = b.list(args);
                    if a.len() != st.len() {
                        cand[callee.index()] = None;
                        continue;
                    }
                    for (k, &v) in a.iter().enumerate() {
                        let c = match b.value_inst_data(b.resolve(v)) {
                            Some(&InstData::Iconst { ty, imm }) => Some((ty, imm)),
                            _ => None,
                        };
                        st[k] = match (st[k], c) {
                            (Arg::Unseen, Some((t, x))) => Arg::Const(t, x),
                            (Arg::Const(t, x), Some((t2, x2))) if t == t2 && x == x2 => Arg::Const(t, x),
                            _ => Arg::Varies,
                        };
                    }
                }
                _ => {}
            }
        }
    }
    let mut replaced = 0;
    for (i, st) in cand.into_iter().enumerate() {
        let Some(st) = st else { continue };
        if !st.iter().any(|a| matches!(a, Arg::Const(..))) {
            continue;
        }
        let Some(body) = m.bodies[i].as_mut() else { continue };
        let Some(entry) = body.entry_block() else { continue };
        let params = body.block_params(entry).to_vec();
        if params.len() != st.len() {
            continue;
        }
        // The entry's parameters are the arguments only if nothing jumps
        // back to it.
        let mut reentered = false;
        for &b in &body.layout {
            if let Some(t) = body.terminator(b) {
                body.for_each_dest(t, |d| reentered |= d.block == entry);
            }
        }
        if reentered {
            continue;
        }
        body.resolve_all_aliases();
        let insts: Vec<_> = body.layout_insts().map(|(_, i)| i).collect();
        let mut new_insts = Vec::new();
        for (k, a) in st.iter().enumerate() {
            let Arg::Const(ty, imm) = *a else { continue };
            let p = params[k];
            if body.value_type(p) != ty {
                continue;
            }
            // Only where the constant decides something (a compare, a
            // branch, a select): elsewhere the argument's register is as
            // good as a constant, and cheaper than materializing it.
            let deciding = insts.iter().any(|&i| match *body.inst(i) {
                InstData::Icmp { args, .. } => args.contains(&p),
                InstData::Select { cond, .. } | InstData::Brif { cond, .. } => cond == p,
                InstData::Switch { arg, .. } => arg == p,
                _ => false,
            });
            if !deciding {
                continue;
            }
            let ci = body.make_inst(InstData::Iconst { ty, imm }, &[ty]);
            let c = body.first_result(ci);
            new_insts.push(ci);
            for &inst in &insts {
                match body.inst_mut(inst) {
                    InstData::Icmp { args, .. } => {
                        for a in args.iter_mut().filter(|a| **a == p) {
                            *a = c;
                        }
                    }
                    InstData::Select { cond, .. } | InstData::Brif { cond, .. } if *cond == p => *cond = c,
                    InstData::Switch { arg, .. } if *arg == p => *arg = c,
                    _ => {}
                }
            }
            replaced += 1;
        }
        if !new_insts.is_empty() {
            specialized(i);
        }
        let ib = &mut body.blocks[entry.index()].insts;
        ib.splice(0..0, new_insts);
    }
    replaced
}
