//! Share a monomorphized body whose only specialization is the function it
//! calls. Original entry points bind that callee to an extra pointer argument.
//! This runs after the per-function pipeline, on compact, numbered SSA.
use std::hash::{Hash, Hasher};

use forge_ir::*;
use rustc_hash::{FxHashMap, FxHasher};

fn local_call(d: InstData, decls: &ModuleDecls) -> Option<(FuncId, ValueList)> {
    let InstData::Call { callee, args } = d else {
        return None;
    };
    (decls.func(callee).linkage == Linkage::Local && !decls.func(callee).name.starts_with("__forge_")).then_some((callee, args))
}

fn fingerprint(f: &Function, decls: &ModuleDecls) -> u64 {
    let mut h = FxHasher::default();
    f.sig.hash(&mut h);
    f.pool.hash(&mut h);
    for &d in &f.insts {
        if let Some((_, args)) = local_call(d, decls) {
            InstData::Call { callee: FuncId::INVALID, args }.hash(&mut h);
        } else {
            d.hash(&mut h);
        }
    }
    h.finish()
}

// Only the direct calls of 'from' are allowed to differ. Their positions,
// argument lists, physical signatures and unwind behaviour must all agree.
fn binding(f: &Function, g: &Function, decls: &ModuleDecls) -> Option<(FuncId, FuncId)> {
    if f.sig != g.sig
        || f.aarch64_fp16 != g.aarch64_fp16
        || f.insts.len() != g.insts.len()
        || f.values != g.values
        || f.results != g.results
        || f.pool != g.pool
        || f.layout != g.layout
        || f.blocks != g.blocks
        || f.sigs != g.sigs
        || f.slots != g.slots
        || f.switches != g.switches
    {
        return None;
    }
    let (&a, &b) = f.insts.iter().zip(&g.insts).find(|(a, b)| a != b)?;
    let (from, _) = local_call(a, decls)?;
    let (to, _) = local_call(b, decls)?;
    let (x, y) = (decls.func(from), decls.func(to));
    if x.sig != y.sig || x.sig.variadic_from.is_some() || x.noreturn != y.noreturn || x.nounwind != y.nounwind {
        return None;
    }
    for (&a, &b) in f.insts.iter().zip(&g.insts) {
        let expected = match a {
            InstData::Call { callee, args } if callee == from => InstData::Call { callee: to, args },
            d => d,
        };
        if expected != b {
            return None;
        }
    }
    Some((from, to))
}

fn wrapper(name: String, sig: Signature, helper: FuncId, target: FuncId) -> Function {
    let mut f = Function::new(name, sig.clone());
    let b = f.append_block();
    let mut args: Vec<_> = sig.params.iter().map(|p| f.append_block_param(b, p.ty)).collect();
    let p = f.make_inst(InstData::SymbolAddr { sym: Symbol::Func(target), offset: 0 }, &[Type::PTR]);
    f.append_inst(b, p);
    args.push(f.first_result(p));
    let args = f.make_list(&args);
    let results: Vec<_> = sig.returns.iter().map(|p| p.ty).collect();
    let call = f.make_inst(InstData::Call { callee: helper, args }, &results);
    f.append_inst(b, call);
    let vals: Vec<_> = f.inst_results(call).collect();
    let args = f.make_list(&vals);
    let ret = f.make_inst(InstData::Return { args }, &[]);
    f.append_inst(b, ret);
    f
}

pub fn run(m: &mut Module) {
    if !m.decls.whole_program || m.decls.debug.is_some() {
        return;
    }
    let mut buckets = Vec::<Vec<FuncId>>::new();
    let mut keys = FxHashMap::<u64, usize>::default();
    for (id, f) in m.defined_funcs() {
        let decl = m.decls.func(id);
        if !(decl.drop_glue || decl.cold)
            || f.insts.len() < 32
            || !f.locs.is_empty()
            || f.sig.variadic_from.is_some()
            || f.sig.params.len() >= 7
            || f.sig.params.iter().any(|p| matches!(p.purpose, ArgPurpose::ByVal { .. }))
            || m.decls.func(id).linkage != Linkage::Local
            || !f.insts.iter().any(|&d| local_call(d, &m.decls).is_some())
        {
            continue;
        }
        let Some(entry) = f.entry_block() else {
            continue;
        };
        if f.layout.iter().any(|&b| f.successors(b).contains(&entry)) {
            continue;
        }
        let k = *keys.entry(fingerprint(f, &m.decls)).or_insert_with(|| {
            buckets.push(Vec::new());
            buckets.len() - 1
        });
        buckets[k].push(id);
    }
    for ids in buckets.iter().filter(|ids| ids.len() > 1) {
        let mut done = vec![false; ids.len()];
        for (k, &rep) in ids.iter().enumerate() {
            if done[k] {
                continue;
            }
            let f = m.bodies[rep.index()].as_ref().unwrap();
            let mut from = None;
            let mut members = Vec::new();
            for j in k + 1..ids.len() {
                if done[j] {
                    continue;
                }
                let g = m.bodies[ids[j].index()].as_ref().unwrap();
                if let Some((a, b)) = binding(f, g, &m.decls)
                    && from.is_none_or(|x| x == a)
                {
                    from = Some(a);
                    members.push((ids[j], b));
                    done[j] = true;
                }
            }
            let Some(from) = from else { continue };
            members.push((rep, from));
            let mut body = f.clone();
            body.ro_args.clear();
            body.noalias_args.clear();
            body.deref_args.clear();
            body.name = format!("forge.shared.{}", rep.0);
            while m.decls.func_by_name(&body.name).is_some() || m.decls.data_by_name(&body.name).is_some() {
                body.name.push('_');
            }
            body.sig.params.push(AbiParam::new(Type::PTR));
            let p = body.append_block_param(body.entry_block().unwrap(), Type::PTR);
            let sig = SigRef::new(body.sigs.len());
            body.sigs.push(m.decls.func(from).sig.clone());
            for d in &mut body.insts {
                if let InstData::Call { callee, args } = *d
                    && callee == from
                {
                    *d = InstData::CallIndirect { callee: p, sig, args };
                }
            }
            let helper = m.declare_func(&body.name, body.sig.clone(), Linkage::Local);
            m.decls.funcs[helper.index()].cold = members.iter().all(|&(id, _)| m.decls.func(id).cold);
            let fp16 = body.aarch64_fp16;
            m.define_func(helper, body);
            for (id, target) in members {
                let d = m.decls.func(id);
                let mut thunk = wrapper(d.name.clone(), d.sig.clone(), helper, target);
                thunk.aarch64_fp16 = fp16;
                m.define_func(id, thunk);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forge_interp::{Interpreter, Val};

    fn specialized_module() -> Module {
        let mut src = String::new();
        for (name, constant) in [("one", 1), ("two", 2)] {
            src += &format!(
                "func @{name}(i64) -> i64 local {{\nblock0(v0: i64):\n  v1 = iconst.i64 {constant}\n  v2 = iadd v0, v1\n  return v2\n}}\n"
            );
        }
        for (name, callee) in [("a", "one"), ("b", "two")] {
            src += &format!("func @{name}(i64) -> i64 local cold {{\nblock0(v0: i64):\n");
            for k in 1..32 {
                src += &format!("  v{k} = iadd v{}, v0\n", k - 1);
            }
            src += &format!("  v32 = call @{callee}(v31)\n  return v32\n}}\n");
        }
        src += "func @caller(i64) -> i64 export {\n  sig0 = (i64) -> i64\nblock0(v0: i64):\n  v1 = call @a(v0)\n  v2 = symbol_addr @b\n  v3 = call_indirect sig0, v2(v1)\n  return v3\n}\n";
        let mut m = forge_ir::parse::parse_module(&src).unwrap();
        m.decls.whole_program = true;
        m
    }

    #[test]
    fn specialized_entry_points_bind_the_original_callee() {
        let mut m = specialized_module();
        for name in ["a", "b"] {
            let id = m.decls.func_by_name(name).unwrap();
            m.bodies[id.index()].as_mut().unwrap().aarch64_fp16 = Some(false);
        }
        let call = |m: &Module| Interpreter::new(m).call("caller", &[Val::i64(3)]).unwrap();
        let size = |m: &Module| m.defined_funcs().map(|(_, f)| f.num_live_insts()).sum::<usize>();
        let before = call(&m);
        let old_size = size(&m);
        let n = m.decls.funcs.len();
        run(&mut m);
        forge_ir::verify::verify_module(&m).unwrap();
        assert_eq!(m.decls.funcs.len(), n + 1);
        for name in ["a", "b", &m.decls.funcs[n].name] {
            let id = m.decls.func_by_name(name).unwrap();
            assert_eq!(m.bodies[id.index()].as_ref().unwrap().aarch64_fp16, Some(false));
        }
        assert_eq!(call(&m), before);
        assert!(size(&m) < old_size);
    }

    #[test]
    fn a_shared_body_requires_the_same_target_features() {
        let mut m = specialized_module();
        for (name, enabled) in [("a", true), ("b", false)] {
            let id = m.decls.func_by_name(name).unwrap();
            m.bodies[id.index()].as_mut().unwrap().aarch64_fp16 = Some(enabled);
        }
        let n = m.decls.funcs.len();
        run(&mut m);
        assert_eq!(m.decls.funcs.len(), n);
        forge_ir::verify::verify_module(&m).unwrap();
    }
}
