//! Compaction: renumbers blocks, values and instructions densely in layout
//! order and drops everything unreferenced (dead instructions and values,
//! aliases, unused value-pool entries, stack slots, signatures and switch
//! tables). Run last so the backend gets tight arrays.

use forge_ir::*;

use crate::PassCtx;

pub fn run(f: &mut Function, _cx: &PassCtx) -> bool {
    compact(f);
    false
}

pub fn compact(f: &mut Function) {
    let mut g = Function::new(std::mem::take(&mut f.name), std::mem::take(&mut f.sig));
    g.ro_args = std::mem::take(&mut f.ro_args);
    g.noalias_args = std::mem::take(&mut f.noalias_args);
    g.deref_args = std::mem::take(&mut f.deref_args);
    g.heap_promoted = f.heap_promoted;
    g.opt_cap = f.opt_cap;
    g.pre_opt = f.pre_opt;
    g.aarch64_fp16 = f.aarch64_fp16;
    let nb = f.blocks.len();
    // The new function's tables are filled to known sizes: allocate once.
    let ninsts: usize = f.layout.iter().map(|&b| f.block_insts(b).len()).sum();
    let mut blocks = Vec::with_capacity(f.layout.len());
    g.layout.reserve(f.layout.len());
    g.insts.reserve(ninsts);
    g.results.reserve(ninsts);
    g.values.reserve(ninsts);
    let mut bmap = vec![Block::INVALID; nb];
    let mut vmap = vec![Value::INVALID; f.values.len()];
    let mut smap = vec![StackSlot::INVALID; f.slots.len()];
    let mut sigmap = vec![SigRef::INVALID; f.sigs.len()];

    // Assign every value before remapping uses, including forward references.
    // Keep the old instruction IDs in the live blocks until that second pass.
    for &b in &f.layout {
        let new_block = Block::new(blocks.len());
        bmap[b.index()] = new_block;
        g.layout.push(new_block);
        let mut block = std::mem::take(&mut f.blocks[b.index()]);
        for (idx, p) in block.params.iter_mut().enumerate() {
            let param = g.make_value(f.value_type(*p), ValueDef::Param(new_block, idx as u16));
            vmap[p.index()] = param;
            *p = param;
        }
        for &i in &block.insts {
            let ni = Inst::new(g.results.len());
            let results = f.results[i.index()];
            g.results.push(Results { first: g.values.len() as u32, len: results.len });
            for k in 0..results.len {
                let old = Value(results.first + u32::from(k));
                vmap[old.index()] = g.make_value(f.value_type(old), ValueDef::Result(ni, k));
            }
        }
        blocks.push(block);
    }
    g.emit_order = f.emit_order.iter().filter(|b| bmap[b.index()] != Block::INVALID).map(|b| bmap[b.index()]).collect();
    if !f.locs.is_empty() {
        g.locs.reserve(ninsts);
    }
    let mv = |v: Value| -> Value {
        let r = vmap[f.resolve(v).index()];
        debug_assert!(r.is_valid(), "compact: dangling value {v}");
        r
    };
    for slot in blocks.iter_mut().flat_map(|b| &mut b.insts) {
        let oi = *slot;
        *slot = Inst::new(g.insts.len());
        if !f.locs.is_empty() {
            g.locs.push(f.locs.get(oi.index()).copied().unwrap_or(0));
        }
        let list = |g: &mut Function, l: ValueList| -> ValueList {
            if l.is_empty() {
                return ValueList::EMPTY;
            }
            let start = g.pool.len() as u32;
            g.pool.extend(f.list(l).iter().copied().map(mv));
            ValueList { start, len: l.len }
        };
        let bc = |g: &mut Function, b: &BlockCall| BlockCall { block: bmap[b.block.index()], args: list(g, b.args) };
        let d = match f.insts[oi.index()] {
            InstData::Call { callee, args } => InstData::Call { callee, args: list(&mut g, args) },
            InstData::CallIndirect { sig, callee, args } => {
                if !sigmap[sig.index()].is_valid() {
                    sigmap[sig.index()] = SigRef::new(g.sigs.len());
                    g.sigs.push(f.sigs[sig.index()].clone());
                }
                InstData::CallIndirect { sig: sigmap[sig.index()], callee: mv(callee), args: list(&mut g, args) }
            }
            InstData::Jump { dest } => InstData::Jump { dest: bc(&mut g, &dest) },
            InstData::Brif { cond, then_dest, else_dest } => {
                InstData::Brif { cond: mv(cond), then_dest: bc(&mut g, &then_dest), else_dest: bc(&mut g, &else_dest) }
            }
            InstData::Switch { arg, table } => {
                let t = &f.switches[table.index()];
                let cases = t.cases.iter().map(|(v, b)| (*v, bc(&mut g, b))).collect();
                let default = bc(&mut g, &t.default);
                let table = g.create_switch(SwitchData { cases, default });
                InstData::Switch { arg: mv(arg), table }
            }
            InstData::Return { args } => InstData::Return { args: list(&mut g, args) },
            InstData::Invoke { normal, unwind, catch } => {
                InstData::Invoke { normal: bc(&mut g, &normal), unwind: bc(&mut g, &unwind), catch }
            }
            InstData::StackAddr { slot, offset } => {
                if !smap[slot.index()].is_valid() {
                    let s = f.slots[slot.index()];
                    smap[slot.index()] = g.create_stack_slot(s.size, s.align);
                }
                InstData::StackAddr { slot: smap[slot.index()], offset }
            }
            mut d => {
                remap_fixed(&mut d, &mv);
                d
            }
        };
        g.insts.push(d);
    }
    g.blocks = blocks;
    *f = g;
}

fn remap_fixed(d: &mut InstData, mv: &dyn Fn(Value) -> Value) {
    match d {
        InstData::Unary { arg, .. }
        | InstData::Splat { arg, .. }
        | InstData::ExtractLane { arg, .. }
        | InstData::VUnary { arg, .. }
        | InstData::VReduce { arg, .. }
            | InstData::VBitmask { arg, .. } => *arg = mv(*arg),
        InstData::VSelect { args } => {
            for a in args.iter_mut() {
                *a = mv(*a);
            }
        }
        InstData::Binary { args, .. }
        | InstData::Overflow { args, .. }
        | InstData::Icmp { args, .. }
        | InstData::Fcmp { args, .. }
        | InstData::InsertLane { args, .. }
        | InstData::VBinary { args, .. }
        | InstData::VIcmp { args, .. }
        | InstData::VFcmp { args, .. }
        | InstData::Shuffle { args, .. } => {
            args[0] = mv(args[0]);
            args[1] = mv(args[1]);
        }
        InstData::Select { cond, args } => {
            *cond = mv(*cond);
            args[0] = mv(args[0]);
            args[1] = mv(args[1]);
        }
        InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => *addr = mv(*addr),
        InstData::Store { value, addr, .. } | InstData::AtomicStore { value, addr, .. } => {
            *value = mv(*value);
            *addr = mv(*addr);
        }
        InstData::AtomicRmw { addr, value, .. } => {
            *addr = mv(*addr);
            *value = mv(*value);
        }
        InstData::AtomicCas { addr, expected, replacement, .. } => {
            *addr = mv(*addr);
            *expected = mv(*expected);
            *replacement = mv(*replacement);
        }
        InstData::MemOp { args, .. } => {
            for a in args.iter_mut() {
                *a = mv(*a);
            }
        }
        InstData::Iconst { .. }
        | InstData::Fconst { .. }
        | InstData::VariadicStart
        | InstData::StackAddr { .. }
        | InstData::SymbolAddr { .. }
        | InstData::TlsAddr { .. }
        | InstData::Fence { .. }
        | InstData::Vconst { .. }
        | InstData::LandingPad
        | InstData::Trap { .. } => {}
        InstData::Call { .. }
        | InstData::CallIndirect { .. }
        | InstData::Jump { .. }
        | InstData::Brif { .. }
        | InstData::Switch { .. }
        | InstData::Invoke { .. }
        | InstData::Return { .. } => unreachable!(),
    }
}

#[cfg(test)]
mod half_feature_tests {
    #[test]
    fn compaction_preserves_half_capability() {
        let mut f = forge_ir::Function::new("half", forge_ir::Signature::default());
        f.aarch64_fp16 = Some(false);
        super::compact(&mut f);
        assert_eq!(f.aarch64_fp16, Some(false));
    }
}
