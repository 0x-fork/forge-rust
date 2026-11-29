//! Merge equivalent local monomorphizations after the per-function pipeline,
//! on compact, numbered SSA. Direct-only duplicates can share an entry point.
//! A body specialized on one callee can also be shared through wrappers that
//! bind that callee to an extra pointer argument.
use std::hash::{Hash, Hasher};

use forge_ir::*;
use rustc_hash::{FxHashMap, FxHasher};
use smallvec::SmallVec;

fn local_call(d: InstData, decls: &ModuleDecls) -> Option<(FuncId, ValueList)> {
    let InstData::Call { callee, args } = d else {
        return None;
    };
    (decls.func(callee).linkage == Linkage::Local && !decls.func(callee).name.starts_with("__forge_")).then_some((callee, args))
}

// Keep floating-point operands in their original order because swapping
// them can change the NaN payload the backend propagates.
fn canonical_inst(mut d: InstData) -> InstData {
    match &mut d {
        InstData::Binary { op, args } if op.is_commutative() && !op.is_float() && args[1] < args[0] => {
            args.swap(0, 1);
        }
        InstData::Icmp { cc, args } if args[1] < args[0] => {
            *cc = cc.swap();
            args.swap(0, 1);
        }
        _ => {}
    }
    d
}

fn same_tables(f: &Function, g: &Function) -> bool {
    f.sig == g.sig
        && f.aarch64_fp16 == g.aarch64_fp16
        && f.insts.len() == g.insts.len()
        && f.values == g.values
        && f.results == g.results
        && f.pool == g.pool
        && f.layout == g.layout
        && f.blocks == g.blocks
        && f.sigs == g.sigs
        && f.slots == g.slots
        && f.switches == g.switches
}

fn exact_fingerprint(f: &Function, decl: &FuncDecl) -> u64 {
    let mut h = FxHasher::default();
    f.sig.hash(&mut h);
    f.aarch64_fp16.hash(&mut h);
    (decl.nounwind, decl.noreturn, decl.cold, decl.drop_glue).hash(&mut h);
    f.pool.hash(&mut h);
    for &d in &f.insts {
        canonical_inst(d).hash(&mut h);
    }
    h.finish()
}

/// An unused trailing ABI argument can keep two monomorphizations from
/// sharing a body. Removing it also saves setup at every direct call.
fn trim_unused_trailing_params(m: &mut Module, candidates: &[FuncId]) {
    let mut retained = FxHashMap::default();
    for &id in candidates {
        let f = m.bodies[id.index()].as_mut().unwrap();
        if f.sig.variadic_from.is_some() || f.sig.params.is_empty() || f.sig.params.iter().any(|p| p.purpose != ArgPurpose::Normal) {
            continue;
        }
        let Some(entry) = f.entry_block() else { continue };
        let mut keep = 0;
        for (_, i) in f.layout_insts() {
            f.for_each_arg(i, |v| {
                if let ValueDef::Param(b, k) = f.value_def(f.resolve(v))
                    && b == entry
                {
                    keep = keep.max(usize::from(k) + 1);
                }
            });
            if keep == f.sig.params.len() {
                break;
            }
        }
        if keep == f.sig.params.len() {
            continue;
        }
        f.sig.params.truncate(keep);
        f.blocks[entry.index()].params.truncate(keep);
        f.ro_args.retain(|&(k, _)| (k as usize) < keep);
        f.noalias_args.retain(|&k| (k as usize) < keep);
        f.deref_args.retain(|&(k, _)| (k as usize) < keep);
        m.decls.funcs[id.index()].sig.params.truncate(keep);
        retained.insert(id, keep as u32);
    }
    if retained.is_empty() {
        return;
    }
    for (k, body) in m.bodies.iter_mut().enumerate() {
        let Some(f) = body else { continue };
        let mut changed = retained.contains_key(&FuncId::new(k));
        for d in &mut f.insts {
            if let InstData::Call { callee, args } = d
                && let Some(&len) = retained.get(callee)
            {
                *args = ValueList { len, ..*args };
                changed = true;
            }
        }
        if changed {
            crate::dce::dce(f);
            crate::compact::compact(f);
        }
    }
}

fn merge_direct_duplicates(m: &mut Module) {
    // These entry points may be named by something other than a direct
    // call, even when they have local linkage.
    let mut address_taken = BitSet::new(m.decls.funcs.len());
    if let Some(id) = m.decls.personality {
        address_taken.insert(id.index());
    }
    for data in &m.decls.datas {
        for reloc in &data.relocs {
            if let Symbol::Func(id) = reloc.target {
                address_taken.insert(id.index());
            }
        }
    }
    for (_, f) in m.defined_funcs() {
        for (_, i) in f.layout_insts() {
            if let InstData::SymbolAddr { sym: Symbol::Func(id), .. } = *f.inst(i) {
                address_taken.insert(id.index());
            }
        }
    }
    let candidates: Vec<_> = m.defined_funcs().filter_map(|(id, f)| {
        let decl = m.decls.func(id);
        (decl.linkage == Linkage::Local
            && !address_taken.contains(id.index())
            // Keep individually named no-inline entries, including the
            // slow halves the preceding fast-path pass created.
            && decl.inline != InlineHint::Never
            && !decl.name.starts_with("__forge_")
            && f.locs.is_empty()
            && decl.sig == f.sig).then_some(id)
    }).collect();
    trim_unused_trailing_params(m, &candidates);
    let mut buckets = FxHashMap::<u64, SmallVec<[FuncId; 1]>>::default();
    let mut canonical: Vec<_> = (0..m.decls.funcs.len()).map(FuncId::new).collect();
    // Redirecting calls can expose another layer of equal wrappers.
    for _ in 0..3 {
        buckets.clear();
        let mut changed = false;
        for &id in &candidates {
            let Some(f) = m.body(id) else { continue };
            let decl = m.decls.func(id);
            let bucket = buckets.entry(exact_fingerprint(f, decl)).or_default();
            if let Some(&rep) = bucket.iter().find(|&&rep| {
                let d = m.decls.func(rep);
                let g = m.body(rep).unwrap();
                (decl.nounwind, decl.noreturn, decl.cold, decl.drop_glue) == (d.nounwind, d.noreturn, d.cold, d.drop_glue)
                    && same_tables(f, g)
                    && f.emit_order == g.emit_order
                    && f.insts.iter().map(|&d| canonical_inst(d)).eq(g.insts.iter().map(|&d| canonical_inst(d)))
            }) {
                canonical[id.index()] = rep;
                m.bodies[id.index()] = None;
                changed = true;
            } else {
                bucket.push(id);
            }
        }
        if !changed {
            break;
        }
        for f in m.bodies.iter_mut().flatten() {
            for d in &mut f.insts {
                if let InstData::Call { callee, .. } = d {
                    // Every remaining reference named a live body before
                    // this round. Representatives are chosen in ID order.
                    *callee = canonical[callee.index()];
                }
            }
        }
    }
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
    if !same_tables(f, g) {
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
    if m.decls.debug.is_some() {
        return;
    }
    if std::env::var_os("FORGE_NO_ICF").is_none() {
        merge_direct_duplicates(m);
    }
    if !m.decls.whole_program {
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
    use forge_interp::{Interpreter, Trap, Val};

    #[test]
    fn commuted_integer_bodies_and_their_callers_share_one_entry() {
        let mut m = forge_ir::parse::parse_module(r#"
func @add_a(i64, i64) -> i64 local {
block0(x: i64, y: i64):
  z = iadd x, y
  return z
}
func @add_b(i64, i64) -> i64 local {
block0(x: i64, y: i64):
  z = iadd y, x
  return z
}
func @wrap_a(i64, i64) -> i64 local {
block0(x: i64, y: i64):
  z = call @add_a(x, y)
  return z
}
func @wrap_b(i64, i64) -> i64 local {
block0(x: i64, y: i64):
  z = call @add_b(x, y)
  return z
}
func @caller(i64, i64) -> i64 export {
block0(x: i64, y: i64):
  a = call @wrap_a(x, y)
  b = call @wrap_b(a, x)
  return b
}
"#).unwrap();
        let call = |m: &Module| Interpreter::new(m).call("caller", &[Val::i64(7), Val::i64(11)]).unwrap();
        let before = call(&m);
        merge_direct_duplicates(&mut m);
        forge_ir::verify::verify_module(&m).unwrap();
        for name in ["add_b", "wrap_b"] {
            assert!(m.body(m.decls.func_by_name(name).unwrap()).is_none(), "{m}");
        }
        assert_eq!(m.defined_funcs().count(), 3);
        assert_eq!(call(&m), before);
    }

    #[test]
    fn unused_trailing_parameters_merge_without_dropping_argument_effects() {
        let mut m = forge_ir::parse::parse_module(r#"
decl @effect(i64) -> i64 import
func @short(i64) -> i64 local {
block0(x: i64):
  z = imul x, x
  return z
}
func @long(i64, i64) -> i64 local {
block0(x: i64, unused: i64):
  z = imul x, x
  return z
}
func @kept_abi(i64, i64 byref, i64) -> i64 local {
block0(x: i64, slot: i64, unused: i64):
  z = imul x, x
  return z
}
func @caller(i64) -> i64 export {
block0(x: i64):
  side = call @effect(x)
  a = call @long(x, side)
  b = call @short(a)
  return b
}
"#).unwrap();
        let call = |m: &Module| {
            let called = std::cell::Cell::new(false);
            let mut interp = Interpreter::new(m);
            interp.register_host("effect", |_, args| {
                called.set(true);
                Ok(vec![args[0]])
            });
            let result = interp.call("caller", &[Val::i64(7)]).unwrap();
            assert!(called.get());
            result
        };
        let before = call(&m);
        merge_direct_duplicates(&mut m);
        forge_ir::verify::verify_module(&m).unwrap();
        let long = m.decls.func_by_name("long").unwrap();
        assert!(m.body(long).is_none(), "{m}");
        let kept = m.decls.func_by_name("kept_abi").unwrap();
        assert_eq!(m.decls.func(kept).sig.params.len(), 3);
        assert_eq!(call(&m), before);
    }

    #[test]
    fn observable_entries_and_distinct_target_features_keep_their_bodies() {
        let names = [
            ("direct", "local"),
            ("address", "local"),
            ("relocated", "local"),
            ("personality", "local"),
            ("public", "export"),
            ("hidden", "hidden"),
            ("weak", "weak"),
            ("nounwind", "local nounwind"),
            ("noinline", "local noinline"),
            ("feature", "local"),
        ];
        let mut src = String::new();
        for (name, linkage) in names {
            src += &format!("func @{name}(i64) -> i64 {linkage} {{\nblock0(x: i64):\n  return x\n}}\n");
        }
        src += "func @address_of() -> ptr export {\nblock0:\n  a = symbol_addr @address\n  return a\n}\n";
        let mut m = forge_ir::parse::parse_module(&src).unwrap();
        let fid = |m: &Module, name| m.decls.func_by_name(name).unwrap();
        let cell = m.declare_data("cell", Linkage::Export, DataKind::ReadOnly);
        let target = Symbol::Func(fid(&m, "relocated"));
        m.decls.define_data(cell, 8, vec![0; 8], vec![DataReloc { offset: 0, target, addend: 0 }]);
        m.decls.personality = Some(fid(&m, "personality"));
        let feature = fid(&m, "feature");
        m.bodies[feature.index()].as_mut().unwrap().aarch64_fp16 = Some(true);
        let n = m.defined_funcs().count();
        merge_direct_duplicates(&mut m);
        assert_eq!(m.defined_funcs().count(), n, "{m}");
        forge_ir::verify::verify_module(&m).unwrap();
    }

    #[test]
    fn equivalent_unwind_bodies_merge_without_losing_the_callers_catch() {
        let mut src = String::from("unwind\ndecl @raise(i64) import\n");
        for (name, edge) in [("a", "catch"), ("b", "catch"), ("c", "unwind")] {
            src += &format!(r#"
func @{name}(i64) -> i64 local {{
block0(x: i64):
  call @raise(x)
  invoke block1, {edge} block2
block1:
  return x
block2:
  exc = landingpad
  return exc
}}
"#);
        }
        src += r#"
func @caller(i64) -> i64 export {
block0(x: i64):
  y = call @b(x)
  invoke block1(y), catch block2
block1(y1: i64):
  return y1
block2:
  exc = landingpad
  return exc
}
"#;
        let mut m = forge_ir::parse::parse_module(&src).unwrap();
        let outcomes = |m: &Module| {
            let mut interp = Interpreter::new(m);
            interp.register_host("raise", |_, args| {
                if args[0].bits == 0 { Ok(vec![]) } else { Err(Trap::Unwind(42)) }
            });
            [0, 1].map(|x| interp.call("caller", &[Val::i64(x)]).unwrap())
        };
        let before = outcomes(&m);
        merge_direct_duplicates(&mut m);
        forge_ir::verify::verify_module(&m).unwrap();
        assert!(m.body(m.decls.func_by_name("b").unwrap()).is_none(), "{m}");
        assert!(m.body(m.decls.func_by_name("c").unwrap()).is_some(), "{m}");
        assert_eq!(outcomes(&m), before);
    }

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
