//! Identify equivalent local bodies before whole-program inlining makes
//! different choices for their copies. Bind the surviving calls afterwards,
//! leaving every body specialized for its own call sites separate.

use forge_ir::*;
use rustc_hash::{FxHashMap, FxHasher};
use std::hash::{Hash, Hasher};

fn normalized(mut d: InstData, mut func: impl FnMut(FuncId) -> FuncId) -> InstData {
    match &mut d {
        InstData::Call { callee, .. } => *callee = func(*callee),
        InstData::SymbolAddr {
            sym: Symbol::Func(id), ..
        } => *id = func(*id),
        _ => {}
    }
    d
}

pub(crate) fn classes(m: &Module) -> Vec<Vec<FuncId>> {
    if !m.decls.whole_program || m.decls.debug.is_some() {
        return Vec::new();
    }
    let mut class: Vec<FuncId> = (0..m.decls.funcs.len()).map(FuncId::new).collect();
    let mut groups: Vec<Vec<FuncId>> = Vec::new();
    let mut by_hash = FxHashMap::<u64, Vec<usize>>::default();
    for (id, f) in m.defined_funcs() {
        let d = m.decls.func(id);
        if d.linkage != Linkage::Local || d.sig != f.sig || m.decls.personality == Some(id) {
            continue;
        }
        let mut h = FxHasher::default();
        f.sig.hash(&mut h);
        f.pool.hash(&mut h);
        for &i in &f.insts {
            normalized(i, |_| FuncId::INVALID).hash(&mut h);
        }
        let bucket = by_hash.entry(h.finish()).or_default();
        let slot = bucket
            .iter()
            .copied()
            .find(|&k| {
                let other = groups[k][0];
                let g = m.bodies[other.index()].as_ref().unwrap();
                let e = m.decls.func(other);
                f.sig == g.sig
                    && f.pool == g.pool
                    && f.layout == g.layout
                    && f.blocks == g.blocks
                    && f.results == g.results
                    && f.values == g.values
                    && f.sigs == g.sigs
                    && f.slots == g.slots
                    && f.switches == g.switches
                    && f.ro_args == g.ro_args
                    && f.deref_args == g.deref_args
                    && f.noalias_args == g.noalias_args
                    && f.opt_cap == g.opt_cap
                    && d.inline == e.inline
                    && d.cold == e.cold
                    && d.noreturn == e.noreturn
                    && d.nounwind == e.nounwind
                    && d.drop_glue == e.drop_glue
                    && f.insts.len() == g.insts.len()
                    && f.insts
                        .iter()
                        .zip(&g.insts)
                        .all(|(&a, &b)| normalized(a, |_| FuncId::INVALID) == normalized(b, |_| FuncId::INVALID))
            })
            .unwrap_or_else(|| {
                bucket.push(groups.len());
                groups.push(Vec::new());
                groups.len() - 1
            });
        groups[slot].push(id);
        class[id.index()] = groups[slot][0];
    }
    groups.retain(|g| g.len() > 1);
    // Split until every corresponding call and function pointer names
    // equivalent code. Cyclic references need no special case.
    for _ in 0..64 {
        let mut split = false;
        let mut next = Vec::new();
        for group in groups {
            let mut targets: FxHashMap<Vec<FuncId>, usize> = FxHashMap::default();
            for id in group {
                let mut refs = Vec::new();
                for &i in &m.bodies[id.index()].as_ref().unwrap().insts {
                    normalized(i, |g| {
                        refs.push(class[g.index()]);
                        g
                    });
                }
                let k = *targets.entry(refs).or_insert_with(|| {
                    next.push(Vec::new());
                    next.len() - 1
                });
                next[k].push(id);
            }
            split |= targets.len() > 1;
        }
        if !split {
            return next;
        }
        for g in &next {
            for &id in g {
                class[id.index()] = g[0];
            }
        }
        next.retain(|g| g.len() > 1);
        groups = next;
    }
    Vec::new()
}

pub(crate) fn bind(m: &mut Module, groups: Vec<Vec<FuncId>>, specialized: &BitSet) -> bool {
    // Late binding changes what the subsequent outliner sees. For small
    // programs the object writer already folds nearly all these copies.
    // Require about a page of bodies that actually diverged during
    // inlining before redirecting the original call graph.
    bind_with(m, groups, specialized, 1024)
}

fn bind_with(m: &mut Module, groups: Vec<Vec<FuncId>>, specialized: &BitSet, minimum_insts: usize) -> bool {
    if groups.is_empty() {
        return false;
    }
    let mut changed = false;
    let mut divergent_insts = 0;
    let mut rep: Vec<FuncId> = (0..m.decls.funcs.len()).map(FuncId::new).collect();
    for mut group in groups {
        group.retain(|id| !specialized.contains(id.index()) && m.bodies[id.index()].is_some());
        if group.len() < 2 {
            continue;
        }
        let id = *group
            .iter()
            .min_by_key(|id| m.bodies[id.index()].as_ref().unwrap().num_live_insts())
            .unwrap();
        let size = m.body(id).unwrap().num_live_insts();
        changed = true;
        for f in group {
            let other = m.body(f).unwrap().num_live_insts();
            if other != size {
                divergent_insts += other;
            }
            rep[f.index()] = id;
        }
    }
    if !changed || divergent_insts < minimum_insts {
        return false;
    }
    for f in m.bodies.iter_mut().flatten() {
        for d in &mut f.insts {
            *d = normalized(*d, |id| rep[id.index()]);
        }
    }
    for d in &mut m.decls.datas {
        for r in &mut d.relocs {
            if let Symbol::Func(id) = &mut r.target {
                *id = rep[id.index()];
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equivalent_call_graphs_fold_but_distinct_leaf_targets_do_not() {
        let mut src = String::from("decl @x(i64) -> i64 import\ndecl @y(i64) -> i64 import\n");
        for (name, target) in [("a", "x"), ("b", "x"), ("c", "y"), ("aa", "a"), ("bb", "b"), ("cc", "c")] {
            src += &format!("func @{name}(i64) -> i64 local {{\nblock0(v0: i64):\n v1 = call @{target}(v0)\n return v1\n}}\n");
        }
        src += "func @use(i64) -> i64 export {\nblock0(v0: i64):\n v1 = call @aa(v0)\n v2 = call @bb(v1)\n v3 = call @cc(v2)\n return v3\n}";
        let mut m = forge_ir::parse::parse_module(&src).unwrap();
        m.decls.whole_program = true;
        let groups = classes(&m);
        let id = |name| m.decls.func_by_name(name).unwrap();
        let (a, b, aa, bb, cc, caller) = (id("a"), id("b"), id("aa"), id("bb"), id("cc"), id("use"));
        assert!(groups.iter().any(|g| g == &[a, b]));
        assert!(groups.iter().any(|g| g == &[aa, bb]));
        // One child now relies on its call sites passing a particular
        // constant. Its own remaining calls must still name it.
        let mut specialized = BitSet::new(m.decls.funcs.len());
        specialized.insert(b.index());
        let body = m.bodies[bb.index()].as_mut().unwrap();
        let b0 = body.entry_block().unwrap();
        let value = body.make_inst(InstData::Iconst { ty: Type::I64, imm: 1 }, &[Type::I64]);
        body.blocks[b0.index()].insts.insert(0, value);
        assert!(!bind(&mut m, groups.clone(), &specialized));
        assert!(bind_with(&mut m, groups, &specialized, 1));
        let calls = |id: FuncId| {
            m.bodies[id.index()]
                .as_ref()
                .unwrap()
                .insts
                .iter()
                .filter_map(|d| {
                    if let InstData::Call { callee, .. } = d {
                        Some(*callee)
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(calls(caller), [aa, aa, cc]);
        assert_eq!(calls(bb), [b]);
        forge_ir::verify::verify_module(&m).unwrap();
    }
}
