//! Share repeated, non-returning cold blocks after all inlining decisions.
//!
//! Stack addresses stay in the caller; the helper receives their pointers.
//! Only a final direct cold call may unwind, so an invoking caller keeps
//! exactly the same cleanup edge around the new call.

use forge_ir::*;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

#[derive(PartialEq, Eq, Hash)]
struct Key {
    insts: Vec<InstData>,
    values: Vec<ValueData>,
    pool: Vec<Value>,
}

struct Site {
    func: FuncId,
    block: Block,
    args: SmallVec<[Value; 4]>,
}

struct Group {
    body: Function,
    cost: usize,
    sites: Vec<Site>,
}

fn candidate(f: &Function, b: Block, decls: &ModuleDecls, outside: &[bool]) -> Option<(Function, SmallVec<[Value; 4]>, usize)> {
    let insts = f.block_insts(b);
    if Some(b) == f.entry_block() || !(10..=40).contains(&insts.len()) {
        return None;
    }
    let (&term, body) = insts.split_last()?;
    let trap = match *f.inst(term) {
        InstData::Trap { code } => code,
        InstData::Invoke { normal, unwind, .. } if normal.args.is_empty() && unwind.args.is_empty() => {
            let &[t] = f.block_insts(normal.block) else { return None };
            let InstData::Trap { code } = *f.inst(t) else { return None };
            code
        }
        _ => return None,
    };
    let (&call, prefix) = body.split_last()?;
    let InstData::Call { callee, .. } = *f.inst(call) else { return None };
    if !decls.func(callee).cold || prefix.iter().any(|&i| f.inst(i).is_call() || matches!(f.inst(i), InstData::LandingPad | InstData::VariadicStart)) {
        return None;
    }
    if body.iter().any(|&i| !matches!(f.inst(i), InstData::StackAddr { .. }) && f.inst_results(i).any(|v| outside[v.index()])) {
        return None;
    }
    let mut helper = Function::new("", Signature::default());
    helper.aarch64_fp16 = f.aarch64_fp16;
    let entry = helper.append_block();
    helper.blocks[entry.index()].cold = true;
    let mut map: FxHashMap<Value, Value> = FxHashMap::default();
    let mut args = SmallVec::<[Value; 4]>::new();
    let mut cost = 0;
    for &i in body {
        if matches!(f.inst(i), InstData::StackAddr { .. }) {
            continue;
        }
        for a in f.inst_args(i) {
            let a = f.resolve(a);
            if let std::collections::hash_map::Entry::Vacant(e) = map.entry(a) {
                if args.len() == 4 {
                    return None;
                }
                let p = helper.append_block_param(entry, f.value_type(a));
                e.insert(p);
                args.push(a);
            }
        }
        let data = match *f.inst(i) {
            InstData::Call { callee, args } => InstData::Call { callee, args: helper.make_list(f.list(args)) },
            d => d,
        };
        cost += match data {
            InstData::Call { .. } => 3,
            InstData::SymbolAddr { .. } | InstData::TlsAddr { .. } => 2,
            _ => 1,
        };
        let tys: SmallVec<[Type; 2]> = f.inst_results(i).map(|v| f.value_type(v)).collect();
        let ni = helper.make_inst(data, &tys);
        helper.map_args(ni, |v| map[&f.resolve(v)]);
        helper.append_inst(entry, ni);
        for (v, nv) in f.inst_results(i).zip(helper.inst_results(ni)) {
            map.insert(v, nv);
        }
    }
    let ti = helper.make_inst(InstData::Trap { code: trap }, &[]);
    helper.append_inst(entry, ti);
    helper.sig = Signature::new(&args.iter().map(|&a| f.value_type(a)).collect::<Vec<_>>(), &[]);
    Some((helper, args, cost))
}

pub fn run(m: &mut Module) -> bool {
    let mut groups = Vec::<Group>::new();
    let mut seen = FxHashMap::<Key, usize>::default();
    for (fid, f) in m.defined_funcs() {
        if !f.layout.iter().any(|&b| f.blocks[b.index()].cold && f.block_insts(b).len() >= 10) {
            continue;
        }
        let mut home = vec![Block::INVALID; f.values.len()];
        for &b in &f.layout {
            for &i in f.block_insts(b) {
                for v in f.inst_results(i) {
                    home[v.index()] = b;
                }
            }
        }
        let mut outside = vec![false; f.values.len()];
        for &b in &f.layout {
            for &i in f.block_insts(b) {
                f.for_each_arg(i, |v| {
                    let v = f.resolve(v);
                    outside[v.index()] |= home[v.index()] != b;
                });
            }
        }
        for &b in &f.layout {
            if !f.blocks[b.index()].cold {
                continue;
            }
            let Some((body, args, cost)) = candidate(f, b, &m.decls, &outside) else { continue };
            let key = Key { insts: body.insts.clone(), values: body.values.clone(), pool: body.pool.clone() };
            let n = *seen.entry(key).or_insert_with(|| {
                groups.push(Group { body, cost, sites: Vec::new() });
                groups.len() - 1
            });
            groups[n].sites.push(Site { func: fid, block: b, args });
        }
    }
    let mut changed = false;
    for mut g in groups {
        let call_cost = 1 + g.body.sig.params.len();
        if g.sites.len() < 2 || g.cost <= call_cost || (g.cost - call_cost) * g.sites.len() <= g.cost + 8 {
            continue;
        }
        let mut n = m.decls.funcs.len();
        let name = loop {
            let name = format!("__forge_cold_{n}");
            if m.decls.func_by_name(&name).is_none() {
                break name;
            }
            n += 1;
        };
        let id = m.declare_func(&name, g.body.sig.clone(), Linkage::Local);
        m.decls.funcs[id.index()].cold = true;
        m.decls.funcs[id.index()].inline = InlineHint::Never;
        g.body.name = name;
        m.define_func(id, g.body);
        for site in g.sites {
            let f = m.bodies[site.func.index()].as_mut().unwrap();
            let term = f.terminator(site.block).unwrap();
            let old_call = f.block_insts(site.block)[f.block_insts(site.block).len() - 2];
            let loc = f.locs.get(old_call.index()).copied().unwrap_or(0);
            let args = f.make_list(&site.args);
            let call = f.make_inst(InstData::Call { callee: id, args }, &[]);
            let mut kept: Vec<Inst> = f.block_insts(site.block).iter().copied().filter(|&i| matches!(f.inst(i), InstData::StackAddr { .. })).collect();
            kept.extend([call, term]);
            f.blocks[site.block.index()].insts = kept;
            if loc != 0 {
                f.locs.resize(f.insts.len(), 0);
                f.locs[call.index()] = loc;
            }
        }
        changed = true;
    }
    changed
}
