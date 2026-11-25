//! Shared helpers for the passes: constants, edges, use counts, CFG utilities.

use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

use forge_ir::analysis::{Cfg, DomTree, LoopInfo, reverse_postorder};
use forge_ir::*;
use smallvec::SmallVec;

// ------------------------------------------------------------------ constants

#[inline]
pub fn mask(ty: Type, bits: u128) -> u128 {
    let w = ty.bits();
    if w >= 128 { bits } else { bits & ((1u128 << w) - 1) }
}

#[inline]
pub fn sext(ty: Type, bits: u128) -> i128 {
    let s = 128 - ty.bits();
    ((bits << s) as i128) >> s
}

/// Canonical bits of an `iconst` / `fconst` instruction.
pub fn inst_const_bits(d: &InstData) -> Option<(Type, u128)> {
    match *d {
        InstData::Iconst { ty, imm } => Some((ty, mask(ty, imm as i128 as u128))),
        InstData::Fconst { ty, bits } => {
            Some((ty, if ty == Type::F32 { bits as u32 as u128 } else { bits as u128 }))
        }
        _ => None,
    }
}

/// If `v` is an integer constant, its type and (masked) bits.
#[inline]
/// True if `v` is provably nonzero (`nonnull` markers, stack/symbol
/// addresses with strong references, nonzero constants, and selects/extensions of those).
pub fn known_nonzero(f: &Function, decls: &ModuleDecls, v: Value) -> bool {
    fn go(f: &Function, decls: &ModuleDecls, v: Value, d: u32) -> bool {
        match f.value_inst_data(f.resolve(v)) {
            Some(&InstData::Iconst { ty, imm }) => mask(ty, imm as i128 as u128) != 0,
            Some(InstData::Unary { op: UnaryOp::NonNull, .. })
            | Some(InstData::StackAddr { .. })
            | Some(InstData::TlsAddr { .. }) => true,
            Some(&InstData::SymbolAddr { sym, .. }) => {
                let linkage = match sym {
                    Symbol::Func(id) => decls.func(id).linkage,
                    Symbol::Data(id) => decls.data(id).linkage,
                };
                linkage != Linkage::WeakImport
            }
            Some(&InstData::Unary { op: UnaryOp::Uext | UnaryOp::Sext, arg, .. }) if d < 4 => go(f, decls, arg, d + 1),
            Some(&InstData::Select { args: [a, b], .. }) if d < 4 => go(f, decls, a, d + 1) && go(f, decls, b, d + 1),
            // x + k with k != 0 that cannot wrap (niche-encoded enum
            // discriminants: `uext(tag - base) + 1`).
            Some(&InstData::Binary { op: BinaryOp::Iadd, args: [a, b] }) => {
                let ty = f.value_type(v);
                let full = mask(ty, u128::MAX);
                let no_wrap = |x: Value, k: Value| {
                    iconst_of(f, k).is_some_and(|(_, k)| k != 0 && crate::instcombine::umax_of(f, x, 0).checked_add(k).is_some_and(|s| s <= full))
                };
                no_wrap(a, b) || no_wrap(b, a)
            }
            Some(&InstData::Binary { op: BinaryOp::Bor, args: [a, b] }) if d < 4 => go(f, decls, a, d + 1) || go(f, decls, b, d + 1),
            _ => false,
        }
    }
    go(f, decls, v, 0)
}

pub fn iconst_of(f: &Function, v: Value) -> Option<(Type, u128)> {
    match f.value_inst_data(v)? {
        &InstData::Iconst { ty, imm } => Some((ty, mask(ty, imm as i128 as u128))),
        _ => None,
    }
}

/// Integer or float constant bits.
#[inline]
pub fn const_of(f: &Function, v: Value) -> Option<(Type, u128)> {
    inst_const_bits(f.value_inst_data(v)?)
}

/// The `InstData` materializing a constant, or `None` if an i128 value does
/// not fit the sign-extended 64-bit immediate.
pub fn const_data(ty: Type, bits: u128) -> Option<InstData> {
    match ty {
        Type::F16 => Some(InstData::Fconst { ty, bits: bits as u16 as u64 }),
        Type::F32 => Some(InstData::Fconst { ty, bits: bits as u32 as u64 }),
        Type::F64 => Some(InstData::Fconst { ty, bits: bits as u64 }),
        Type::I128 => {
            let imm = bits as u64 as i64;
            (imm as i128 as u128 == bits).then_some(InstData::Iconst { ty, imm })
        }
        Type::I64 => Some(InstData::Iconst { ty, imm: bits as u64 as i64 }),
        // No v128 constants in the IR.
        Type::V128 => None,
        _ => Some(InstData::Iconst { ty, imm: mask(ty, bits) as i64 }),
    }
}

/// Bits of a `vconst` (lane 0 in the low bits).
#[inline]
pub fn vconst_of(f: &Function, v: Value) -> Option<u128> {
    match f.value_inst_data(v)? {
        InstData::Vconst { bits } => Some(bits[0] as u128 | (bits[1] as u128) << 64),
        _ => None,
    }
}

/// `InstData` of a 128-bit vector constant.
#[inline]
pub fn vconst_data(bits: u128) -> InstData {
    InstData::Vconst { bits: [bits as u64, (bits >> 64) as u64] }
}

/// Creates (but does not place) a `vconst`.
pub fn make_vconst(f: &mut Function, bits: u128) -> (Inst, Value) {
    make1(f, vconst_data(bits), Type::V128)
}

/// Creates (but does not place) a constant instruction.
pub fn make_const(f: &mut Function, ty: Type, bits: u128) -> Option<(Inst, Value)> {
    let d = const_data(ty, bits)?;
    let i = f.make_inst(d, &[ty]);
    Some((i, f.first_result(i)))
}

/// Creates (but does not place) a one-result instruction.
pub fn make1(f: &mut Function, d: InstData, ty: Type) -> (Inst, Value) {
    let i = f.make_inst(d, &[ty]);
    (i, f.first_result(i))
}

// ---------------------------------------------------------------------- edges

/// The `idx`-th successor edge of terminator `term`.
pub fn edge(f: &Function, term: Inst, idx: usize) -> BlockCall {
    match f.insts[term.index()] {
        InstData::Jump { dest } => dest,
        InstData::Brif { then_dest, else_dest, .. } => {
            if idx == 0 {
                then_dest
            } else {
                else_dest
            }
        }
        InstData::Switch { table, .. } => {
            let t = &f.switches[table.index()];
            if idx < t.cases.len() { t.cases[idx].1 } else { t.default }
        }
        InstData::Invoke { normal, unwind, .. } => {
            if idx == 0 {
                normal
            } else {
                unwind
            }
        }
        _ => unreachable!("not a branch"),
    }
}

pub fn edge_mut(f: &mut Function, term: Inst, idx: usize) -> &mut BlockCall {
    if let InstData::Switch { table, .. } = f.insts[term.index()] {
        let t = &mut f.switches[table.index()];
        let n = t.cases.len();
        return if idx < n { &mut t.cases[idx].1 } else { &mut t.default };
    }
    match &mut f.insts[term.index()] {
        InstData::Jump { dest } => dest,
        InstData::Brif { then_dest, else_dest, .. } => {
            if idx == 0 {
                then_dest
            } else {
                else_dest
            }
        }
        InstData::Invoke { normal, unwind, .. } => {
            if idx == 0 {
                normal
            } else {
                unwind
            }
        }
        _ => unreachable!("not a branch"),
    }
}

pub fn num_edges(f: &Function, term: Inst) -> usize {
    match f.insts[term.index()] {
        InstData::Jump { .. } => 1,
        InstData::Brif { .. } | InstData::Invoke { .. } => 2,
        InstData::Switch { table, .. } => f.switches[table.index()].cases.len() + 1,
        _ => 0,
    }
}

/// Incoming edges of every block, `(terminator, edge index)`, stored flat:
/// `edges[b.index()]` is the list of block `b`.
pub struct IncomingEdges {
    start: Vec<u32>,
    data: Vec<(Inst, u32)>,
}

impl std::ops::Index<usize> for IncomingEdges {
    type Output = [(Inst, u32)];
    #[inline]
    fn index(&self, i: usize) -> &[(Inst, u32)] {
        &self.data[self.start[i] as usize..self.start[i + 1] as usize]
    }
}

/// Incoming edges of every block: `(terminator, edge index)`, in layout
/// order of the source blocks.
pub fn incoming_edges(f: &Function) -> IncomingEdges {
    let n = f.blocks.len();
    // Counts at `b + 2`: after the prefix sum `start[b + 1]` is the fill
    // cursor of `b`, and ends up as the start of `b + 1`.
    let mut start = vec![0u32; n + 2];
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            f.for_each_dest(t, |bc| start[bc.block.index() + 2] += 1);
        }
    }
    for i in 1..n + 2 {
        start[i] += start[i - 1];
    }
    let mut data = vec![(Inst::INVALID, 0u32); start[n + 1] as usize];
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            let mut i = 0u32;
            f.for_each_dest(t, |bc| {
                let at = &mut start[bc.block.index() + 1];
                data[*at as usize] = (t, i);
                *at += 1;
                i += 1;
            });
        }
    }
    start.pop();
    IncomingEdges { start, data }
}

/// Removes the block params of `b` where `keep[i]` is false and drops the
/// corresponding arguments on all incoming edges.
pub fn remove_block_params(f: &mut Function, b: Block, keep: &[bool], incoming: &[(Inst, u32)]) {
    if keep.iter().all(|&k| k) {
        return;
    }
    f.retain_block_params(b, keep);
    let mut buf: SmallVec<[Value; 8]> = SmallVec::new();
    for &(t, e) in incoming {
        let bc = edge(f, t, e as usize);
        debug_assert_eq!(bc.block, b);
        buf.clear();
        buf.extend(f.list(bc.args).iter().zip(keep).filter(|&(_, &k)| k).map(|(&v, _)| v));
        let l = f.make_list(&buf);
        edge_mut(f, t, e as usize).args = l;
    }
}

/// Appends `vals` to the args of edge `(term, idx)`.
pub fn append_edge_args(f: &mut Function, term: Inst, idx: usize, vals: &[Value]) {
    if vals.is_empty() {
        return;
    }
    let bc = edge(f, term, idx);
    let mut buf: SmallVec<[Value; 8]> = SmallVec::from_slice(f.list(bc.args));
    buf.extend_from_slice(vals);
    let l = f.make_list(&buf);
    edge_mut(f, term, idx).args = l;
}

// ----------------------------------------------------------------- analyses

/// Block containing each placed instruction (`INVALID` for unplaced ones).
pub fn inst_blocks(f: &Function) -> Vec<Block> {
    let mut m = vec![Block::INVALID; f.insts.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            m[i.index()] = b;
        }
    }
    m
}

/// Number of uses of every (resolved) value among placed instructions.
pub fn use_counts(f: &Function) -> Vec<u32> {
    let mut c = vec![0u32; f.values.len()];
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            f.for_each_arg(i, |v| c[f.resolve(v).index()] += 1);
        }
    }
    c
}

/// Removes blocks not reachable from the entry. Returns true if any was removed.
pub fn remove_unreachable_blocks(f: &mut Function) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    let mut seen = BitSet::new(f.blocks.len());
    let mut stack = Vec::with_capacity(f.layout.len().min(32));
    stack.push(entry);
    seen.insert(entry.index());
    while let Some(b) = stack.pop() {
        if let Some(t) = f.terminator(b) {
            f.for_each_dest(t, |bc| {
                if seen.insert(bc.block.index()) {
                    stack.push(bc.block);
                }
            });
        }
    }
    let before = f.layout.len();
    f.layout.retain(|b| seen.contains(b.index()));
    f.layout.len() != before
}

/// The analyses of one control-flow graph, shared by the passes that run on
/// it ([`analyses`], [`analyses_dom`], [`analyses_loops`]).
pub struct Analyses {
    /// What the analyses depend on besides the edges.
    nblocks: usize,
    entry: Option<Block>,
    pub cfg: Cfg,
    /// Reverse post-order, when asked for without the dominator tree
    /// (which holds the same order).
    rpo: OnceCell<Vec<Block>>,
    dt: OnceCell<DomTree>,
    li: OnceCell<LoopInfo>,
    /// The dominator tree of the graph these analyses replaced in the
    /// cache, for its vectors.
    old_dt: std::cell::Cell<Option<DomTree>>,
}

impl Analyses {
    /// The dominator tree (of [`analyses_dom`] and [`analyses_loops`]).
    #[inline]
    pub fn dt(&self) -> &DomTree {
        self.dt.get().expect("analyses fetched without the dominator tree")
    }
    /// The reachable blocks in reverse post-order (of [`analyses_rpo`], or
    /// with the dominator tree).
    #[inline]
    pub fn rpo(&self) -> &[Block] {
        match self.dt.get() {
            Some(dt) => &dt.rpo,
            None => self.rpo.get().expect("analyses fetched without the block order"),
        }
    }
    /// `FORGE_VERIFY_EACH_PASS`: what the cache hands out for `f` is what
    /// a fresh computation returns.
    fn verify(&self, f: &Function) {
        let cfg = Cfg::compute(f);
        for b in (0..f.blocks.len()).map(Block::new) {
            assert!(
                self.cfg.succs(b) == cfg.succs(b) && self.cfg.preds(b) == cfg.preds(b),
                "forge-opt: stale cached CFG at {b} of {}",
                f.name
            );
        }
        if let Some(rpo) = self.rpo.get() {
            assert!(*rpo == reverse_postorder(f, &cfg), "forge-opt: stale cached block order of {}", f.name);
        }
        if let Some(dt) = self.dt.get() {
            let fresh = DomTree::compute(f, &cfg);
            assert!(*dt == fresh, "forge-opt: stale cached dominator tree of {}", f.name);
            if let Some(li) = self.li.get() {
                assert!(*li == LoopInfo::compute(f, &cfg, &fresh), "forge-opt: stale cached loops of {}", f.name);
            }
        }
    }
    /// The loops (of [`analyses_loops`]).
    #[inline]
    pub fn li(&self) -> &LoopInfo {
        self.li.get().expect("analyses fetched without the loops")
    }
}

thread_local! {
    /// The analyses of the last control-flow graph asked about on this
    /// thread. Most passes rewrite instructions and leave the blocks and
    /// edges alone, so the next pass asks about the same graph.
    static ANALYSES: RefCell<Option<Rc<Analyses>>> = const { RefCell::new(None) };
}

/// The CFG of `f`, from the cache if the blocks, the entry and the edges of
/// `f` are still those it was computed for. The check is one walk over the
/// terminators ([`Cfg::is_current`]), so a pass need not say what it
/// changed, and the result is always what a fresh computation returns: the
/// `Cfg`, `DomTree` and `LoopInfo` are functions of exactly those inputs.
pub fn analyses(f: &Function) -> Rc<Analyses> {
    ANALYSES.with(|c| {
        let mut c = c.borrow_mut();
        if let Some(a) = &*c
            && a.nblocks == f.blocks.len() && a.entry == f.entry_block() && a.cfg.is_current(f) {
                if crate::options().verify_each {
                    a.verify(f);
                }
                return a.clone();
            }
        // The analyses of the graph as it was are computed again in their
        // own vectors, if no pass still holds them.
        let (old_cfg, old_dt) = match c.take().map(Rc::try_unwrap) {
            Some(Ok(old)) => (old.cfg, old.dt.into_inner().or(old.old_dt.into_inner())),
            _ => (Cfg::default(), None),
        };
        let a = Rc::new(Analyses {
            nblocks: f.blocks.len(),
            entry: f.entry_block(),
            cfg: Cfg::compute_in(f, old_cfg),
            rpo: OnceCell::new(),
            dt: OnceCell::new(),
            li: OnceCell::new(),
            old_dt: std::cell::Cell::new(old_dt),
        });
        *c = Some(a.clone());
        a
    })
}

/// [`analyses`] with the reverse post-order of the reachable blocks
/// (`forge_ir::analysis::reverse_postorder`).
pub fn analyses_rpo(f: &Function) -> Rc<Analyses> {
    let a = analyses(f);
    if a.dt.get().is_none() {
        a.rpo.get_or_init(|| reverse_postorder(f, &a.cfg));
    }
    a
}

/// [`analyses`] with the dominator tree.
pub fn analyses_dom(f: &Function) -> Rc<Analyses> {
    let a = analyses(f);
    a.dt.get_or_init(|| DomTree::compute_in(f, &a.cfg, a.old_dt.take().unwrap_or_default()));
    a
}

/// [`analyses`] with the dominator tree and the loops.
pub fn analyses_loops(f: &Function) -> Rc<Analyses> {
    let a = analyses_dom(f);
    a.li.get_or_init(|| LoopInfo::compute(f, &a.cfg, a.dt()));
    a
}

#[inline(always)]
fn res(values: &[ValueData], mut v: Value) -> Value {
    while let ValueDef::Alias(t) = values[v.index()].def {
        v = t;
    }
    v
}

#[inline]
fn res_list(values: &[ValueData], pool: &mut [Value], l: ValueList) {
    for v in &mut pool[l.start as usize..(l.start + l.len) as usize] {
        *v = res(values, *v);
    }
}

/// Resolves the operands of `inst` in place (no allocation).
pub fn resolve_args(f: &mut Function, inst: Inst) {
    let Function { insts, values, pool, switches, .. } = f;
    let r = |v: &mut Value| *v = res(values, *v);
    match &mut insts[inst.index()] {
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
        InstData::Unary { arg, .. }
        | InstData::Splat { arg, .. }
        | InstData::ExtractLane { arg, .. }
        | InstData::VUnary { arg, .. }
        | InstData::VReduce { arg, .. }
            | InstData::VBitmask { arg, .. } => r(arg),
        InstData::VSelect { args } => {
            for a in args.iter_mut() {
                r(a);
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
            let [a, b] = args;
            r(a);
            r(b);
        }
        InstData::Select { cond, args } => {
            r(cond);
            let [a, b] = args;
            r(a);
            r(b);
        }
        InstData::Load { addr, .. } | InstData::AtomicLoad { addr, .. } => r(addr),
        InstData::Store { value, addr, .. } | InstData::AtomicStore { value, addr, .. } => {
            r(value);
            r(addr);
        }
        InstData::AtomicRmw { addr, value, .. } => {
            r(addr);
            r(value);
        }
        InstData::AtomicCas { addr, expected, replacement, .. } => {
            r(addr);
            r(expected);
            r(replacement);
        }
        InstData::MemOp { args, .. } => {
            for a in args.iter_mut() {
                r(a);
            }
        }
        InstData::Call { args, .. } => res_list(values, pool, *args),
        InstData::CallIndirect { callee, args, .. } => {
            r(callee);
            res_list(values, pool, *args);
        }
        InstData::Jump { dest } => res_list(values, pool, dest.args),
        InstData::Brif { cond, then_dest, else_dest } => {
            r(cond);
            res_list(values, pool, then_dest.args);
            res_list(values, pool, else_dest.args);
        }
        InstData::Switch { arg, table } => {
            r(arg);
            let t = &switches[table.index()];
            for (_, bc) in &t.cases {
                res_list(values, pool, bc.args);
            }
            res_list(values, pool, t.default.args);
        }
        InstData::Return { args } => res_list(values, pool, *args),
        InstData::Invoke { normal, unwind, .. } => {
            res_list(values, pool, normal.args);
            res_list(values, pool, unwind.args);
        }
    }
}

/// The invariant every pass maintains: no placed instruction has an
/// aliased operand (passes rely on it to skip resolution). Returns the first
/// offending instruction.
pub fn find_aliased_operand(f: &Function) -> Option<(Block, Inst, Value)> {
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            let mut bad = None;
            f.for_each_arg(i, |v| {
                if bad.is_none() && matches!(f.values[v.index()].def, ValueDef::Alias(_)) {
                    bad = Some(v);
                }
            });
            if let Some(v) = bad {
                return Some((b, i, v));
            }
        }
    }
    None
}

/// Resolves every operand of every placed instruction (cheaper than
/// `Function::resolve_all_aliases`: ignores dead instructions and lists).
pub fn resolve_aliases(f: &mut Function) {
    for bi in 0..f.layout.len() {
        let b = f.layout[bi];
        for k in 0..f.blocks[b.index()].insts.len() {
            let i = f.blocks[b.index()].insts[k];
            resolve_args(f, i);
        }
    }
}

/// Pre-order traversal of the dominator tree (iterative).
pub fn dom_preorder(dt: &DomTree) -> Vec<Block> {
    let mut out = Vec::with_capacity(dt.rpo.len());
    let Some(&entry) = dt.rpo.first() else { return out };
    let mut stack = vec![entry];
    while let Some(b) = stack.pop() {
        out.push(b);
        for &c in dt.children[b.index()].iter().rev() {
            stack.push(c);
        }
    }
    out
}

/// Conservative loop test: false only if every edge goes forward in layout
/// order (then the layout is a topological order and there is no cycle).
pub fn may_have_loops(f: &Function) -> bool {
    let mut pos = vec![u32::MAX; f.blocks.len()];
    for (i, &b) in f.layout.iter().enumerate() {
        pos[b.index()] = i as u32;
    }
    for (i, &b) in f.layout.iter().enumerate() {
        if let Some(t) = f.terminator(b) {
            let mut back = false;
            f.for_each_dest(t, |bc| back |= pos[bc.block.index()] <= i as u32);
            if back {
                return true;
            }
        }
    }
    false
}

/// True if a block's instructions contain anything that writes memory.
pub fn block_writes_memory(f: &Function, b: Block) -> bool {
    f.block_insts(b).iter().any(|&i| f.inst(i).writes_memory())
}

/// Flags loads through [`Function::ro_args`] (in bounds) `readonly notrap
/// scoped`, including loads that inlining brought in. Returns true if any
/// flag changed.
pub fn mark_ro_arg_loads(f: &mut Function) -> bool {
    let Some(entry) = f.entry_block() else { return false };
    if f.ro_args.is_empty() {
        return false;
    }
    let params = f.block_params(entry);
    let ro: SmallVec<[(Value, i64); 4]> =
        f.ro_args.iter().filter_map(|&(i, n)| params.get(i as usize).map(|&p| (p, n as i64))).collect();
    let mut changed = false;
    for &b in &f.layout {
        for &i in f.block_insts(b) {
            let InstData::Load { ty, flags, addr, offset } = *f.inst(i) else { continue };
            let want = MemFlags::READONLY.with(MemFlags::NOTRAP).with(MemFlags::SCOPED);
            if flags.contains(MemFlags::VOLATILE) || flags.contains(want) {
                continue;
            }
            let (base, off) = crate::alias::decompose(f, addr, offset as i64);
            let crate::alias::Base::Val(v) = base else { continue };
            if let Some(&(_, n)) = ro.iter().find(|(p, _)| *p == v)
                && off >= 0
                && off + ty.bytes() as i64 <= n
            {
                changed = true;
            }
        }
    }
    if !changed {
        return false;
    }
    let layout = f.layout.clone();
    for b in layout {
        for k in 0..f.blocks[b.index()].insts.len() {
            let i = f.blocks[b.index()].insts[k];
            let InstData::Load { ty, flags, addr, offset } = *f.inst(i) else { continue };
            if flags.contains(MemFlags::VOLATILE) {
                continue;
            }
            let (base, off) = crate::alias::decompose(f, addr, offset as i64);
            let crate::alias::Base::Val(v) = base else { continue };
            if let Some(&(_, n)) = ro.iter().find(|(p, _)| *p == v)
                && off >= 0
                && off + ty.bytes() as i64 <= n
            {
                let fl = flags.with(MemFlags::READONLY).with(MemFlags::NOTRAP).with(MemFlags::SCOPED);
                *f.inst_mut(i) = InstData::Load { ty, flags: fl, addr, offset };
            }
        }
    }
    true
}

/// Loads that now run on paths where they did not (hoisted out of a branch
/// or out of a loop that may not reach them): a `bool` load only promises
/// 0 or 1 where the program read a `bool`, so the promise goes.
pub(crate) fn drop_speculation_unsafe_flags(f: &mut Function, insts: &[Inst]) {
    for &i in insts {
        if let InstData::Load { flags, .. } = &mut f.insts[i.index()] {
            *flags = flags.without(MemFlags::BOOL);
        }
    }
}
