//! Instruction builder with on-the-fly SSA construction.
//!
//! Frontends declare mutable [`Variable`]s, `def_var`/`use_var` them freely,
//! and the builder inserts block parameters as needed (Braun et al., "Simple
//! and Efficient Construction of Static Single Assignment Form", CC 2013).
//! A block must be *sealed* once all its predecessors are known.

use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::entity::*;
use crate::function::*;
use crate::inst::*;
use crate::types::*;

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Variable(pub u32);

#[derive(Default)]
struct BlockSsa {
    sealed: bool,
    filled: bool,
    preds: SmallVec<[(Block, Inst); 2]>,
    /// Params added while the block was unsealed: (variable, param).
    incomplete: Vec<(Variable, Value)>,
}

/// Reusable SSA-construction state (keep it around between functions to
/// avoid reallocations).
#[derive(Default)]
pub struct SsaState {
    var_types: Vec<Type>,
    defs: FxHashMap<(Variable, Block), Value>,
    blocks: Vec<BlockSsa>,
}

impl SsaState {
    pub fn clear(&mut self) {
        self.var_types.clear();
        self.defs.clear();
        self.blocks.clear();
    }
}

pub struct FunctionBuilder<'a> {
    pub func: &'a mut Function,
    ssa: &'a mut SsaState,
    cur: Option<Block>,
}

impl<'a> FunctionBuilder<'a> {
    pub fn new(func: &'a mut Function, ssa: &'a mut SsaState) -> Self {
        ssa.clear();
        FunctionBuilder { func, ssa, cur: None }
    }

    fn ssa_block(&mut self, b: Block) -> &mut BlockSsa {
        if self.ssa.blocks.len() <= b.index() {
            self.ssa.blocks.resize_with(b.index() + 1, BlockSsa::default);
        }
        &mut self.ssa.blocks[b.index()]
    }

    // -------------------------------------------------------------- blocks

    /// Creates a new block appended to the layout.
    pub fn create_block(&mut self) -> Block {
        let b = self.func.append_block();
        self.ssa_block(b);
        b
    }

    pub fn switch_to_block(&mut self, b: Block) {
        self.cur = Some(b);
    }

    pub fn current_block(&self) -> Option<Block> {
        self.cur
    }

    /// True if the current block already ends in a terminator.
    pub fn is_filled(&self) -> bool {
        self.cur.is_none_or(|b| self.func.terminator(b).is_some())
    }

    pub fn append_block_param(&mut self, b: Block, ty: Type) -> Value {
        self.func.append_block_param(b, ty)
    }

    pub fn set_cold(&mut self, b: Block) {
        self.func.blocks[b.index()].cold = true;
    }

    /// Declares that all predecessors of `b` are now known.
    pub fn seal_block(&mut self, b: Block) {
        if self.ssa_block(b).sealed {
            return;
        }
        let incomplete = std::mem::take(&mut self.ssa_block(b).incomplete);
        for (var, param) in incomplete {
            self.add_param_operands(var, b, param);
        }
        self.ssa_block(b).sealed = true;
    }

    pub fn seal_all_blocks(&mut self) {
        for b in self.func.layout.clone() {
            self.seal_block(b);
        }
    }

    // ----------------------------------------------------------- variables

    pub fn declare_var(&mut self, ty: Type) -> Variable {
        let v = Variable(self.ssa.var_types.len() as u32);
        self.ssa.var_types.push(ty);
        v
    }

    pub fn var_type(&self, var: Variable) -> Type {
        self.ssa.var_types[var.0 as usize]
    }

    pub fn def_var(&mut self, var: Variable, val: Value) {
        let b = self.cur.expect("def_var outside of a block");
        debug_assert_eq!(self.func.value_type(val), self.var_type(var), "def_var type mismatch");
        self.ssa.defs.insert((var, b), val);
    }

    pub fn use_var(&mut self, var: Variable) -> Value {
        let b = self.cur.expect("use_var outside of a block");
        self.read_var(var, b)
    }

    fn read_var(&mut self, var: Variable, b: Block) -> Value {
        if let Some(&v) = self.ssa.defs.get(&(var, b)) {
            return v;
        }
        let ty = self.var_type(var);
        let sb = self.ssa_block(b);
        let val = if !sb.sealed {
            let p = self.func.append_block_param(b, ty);
            self.ssa_block(b).incomplete.push((var, p));
            p
        } else if sb.preds.len() == 1 {
            let pred = sb.preds[0].0;
            self.read_var(var, pred)
        } else if sb.preds.is_empty() {
            // Undefined (or entry block): materialize a zero.
            let inst = self.zero_inst(ty);
            let entry_like = b;
            let insts = &mut self.func.blocks[entry_like.index()].insts;
            insts.insert(0, inst);
            self.func.first_result(inst)
        } else {
            let p = self.func.append_block_param(b, ty);
            self.ssa.defs.insert((var, b), p);
            self.add_param_operands(var, b, p);
            p
        };
        self.ssa.defs.insert((var, b), val);
        val
    }

    fn zero_inst(&mut self, ty: Type) -> Inst {
        if ty == Type::V128 {
            self.func.make_inst(InstData::Vconst { bits: [0, 0] }, &[ty])
        } else if ty.is_float() {
            self.func.make_inst(InstData::Fconst { ty, bits: 0 }, &[ty])
        } else {
            self.func.make_inst(InstData::Iconst { ty, imm: 0 }, &[ty])
        }
    }

    fn add_param_operands(&mut self, var: Variable, b: Block, _param: Value) {
        let preds = self.ssa_block(b).preds.clone();
        for (pred, br) in preds {
            let v = self.read_var(var, pred);
            self.append_branch_arg(br, b, v);
        }
    }

    /// Appends `v` to every edge of `br` that targets `dest`.
    fn append_branch_arg(&mut self, br: Inst, dest: Block, v: Value) {
        let mut edits: SmallVec<[usize; 2]> = SmallVec::new();
        let mut idx = 0;
        self.func.for_each_dest(br, |bc| {
            if bc.block == dest {
                edits.push(idx);
            }
            idx += 1;
        });
        for e in edits {
            let mut list = None;
            let mut i = 0;
            self.func.for_each_dest(br, |bc| {
                if i == e {
                    list = Some(bc.args);
                }
                i += 1;
            });
            let mut l = list.unwrap();
            self.func.list_push(&mut l, v);
            let mut i = 0;
            self.func.for_each_dest_mut(br, |bc| {
                if i == e {
                    bc.args = l;
                }
                i += 1;
            });
        }
    }

    // ------------------------------------------------------------ emission

    /// Appends an instruction to the current block and returns it.
    pub fn ins(&mut self, data: InstData, result_tys: &[Type]) -> Inst {
        let b = self.cur.expect("no current block");
        debug_assert!(self.func.terminator(b).is_none(), "appending to a terminated block {b}");
        let inst = self.func.make_inst(data, result_tys);
        self.func.append_inst(b, inst);
        if data.is_terminator() {
            let mut succs: SmallVec<[Block; 4]> = SmallVec::new();
            self.func.for_each_dest(inst, |bc| {
                if !succs.contains(&bc.block) {
                    succs.push(bc.block)
                }
            });
            for s in succs {
                let sb = self.ssa_block(s);
                debug_assert!(!sb.sealed, "adding predecessor to sealed block {s}");
                sb.preds.push((b, inst));
            }
            self.ssa_block(b).filled = true;
        }
        inst
    }

    fn ins1(&mut self, data: InstData, ty: Type) -> Value {
        let i = self.ins(data, &[ty]);
        self.func.first_result(i)
    }

    #[inline]
    pub fn ty(&self, v: Value) -> Type {
        self.func.value_type(v)
    }

    pub fn iconst(&mut self, ty: Type, imm: i64) -> Value {
        let imm = if ty.bits() < 64 { (imm as u64 & ty.mask()) as i64 } else { imm };
        self.ins1(InstData::Iconst { ty, imm }, ty)
    }
    pub fn f32const(&mut self, x: f32) -> Value {
        self.ins1(InstData::Fconst { ty: Type::F32, bits: x.to_bits() as u64 }, Type::F32)
    }
    pub fn f64const(&mut self, x: f64) -> Value {
        self.ins1(InstData::Fconst { ty: Type::F64, bits: x.to_bits() }, Type::F64)
    }
    pub fn fconst_bits(&mut self, ty: Type, bits: u64) -> Value {
        self.ins1(InstData::Fconst { ty, bits }, ty)
    }
    pub fn unary(&mut self, op: UnaryOp, ty: Type, arg: Value) -> Value {
        self.ins1(InstData::Unary { op, ty, arg }, ty)
    }
    pub fn binary(&mut self, op: BinaryOp, a: Value, b: Value) -> Value {
        let ty = self.ty(a);
        debug_assert_eq!(ty, self.ty(b), "{} operand types differ", op.name());
        self.ins1(InstData::Binary { op, args: [a, b] }, ty)
    }
    pub fn iadd(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Iadd, a, b)
    }
    pub fn isub(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Isub, a, b)
    }
    pub fn imul(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Imul, a, b)
    }
    pub fn band(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Band, a, b)
    }
    pub fn bor(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Bor, a, b)
    }
    pub fn bxor(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Bxor, a, b)
    }
    pub fn ishl(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Ishl, a, b)
    }
    pub fn ushr(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Ushr, a, b)
    }
    pub fn sshr(&mut self, a: Value, b: Value) -> Value {
        self.binary(BinaryOp::Sshr, a, b)
    }
    pub fn iadd_imm(&mut self, a: Value, imm: i64) -> Value {
        if imm == 0 {
            return a;
        }
        let ty = self.ty(a);
        let c = self.iconst(ty, imm);
        self.iadd(a, c)
    }
    pub fn imul_imm(&mut self, a: Value, imm: i64) -> Value {
        if imm == 1 {
            return a;
        }
        let ty = self.ty(a);
        let c = self.iconst(ty, imm);
        self.imul(a, c)
    }
    pub fn band_imm(&mut self, a: Value, imm: i64) -> Value {
        let ty = self.ty(a);
        let c = self.iconst(ty, imm);
        self.band(a, c)
    }
    pub fn overflow(&mut self, op: OverflowOp, a: Value, b: Value) -> (Value, Value) {
        let ty = self.ty(a);
        let i = self.ins(InstData::Overflow { op, args: [a, b] }, &[ty, Type::I8]);
        (self.func.result(i, 0), self.func.result(i, 1))
    }
    pub fn icmp(&mut self, cc: IntCC, a: Value, b: Value) -> Value {
        debug_assert_eq!(self.ty(a), self.ty(b), "icmp operand types differ");
        self.ins1(InstData::Icmp { cc, args: [a, b] }, Type::I8)
    }
    pub fn icmp_imm(&mut self, cc: IntCC, a: Value, imm: i64) -> Value {
        let ty = self.ty(a);
        let c = self.iconst(ty, imm);
        self.icmp(cc, a, c)
    }
    pub fn fcmp(&mut self, cc: FloatCC, a: Value, b: Value) -> Value {
        self.ins1(InstData::Fcmp { cc, args: [a, b] }, Type::I8)
    }
    pub fn select(&mut self, cond: Value, a: Value, b: Value) -> Value {
        let ty = self.ty(a);
        self.ins1(InstData::Select { cond, args: [a, b] }, ty)
    }
    // ---- 128-bit vectors (see `VecShape` for the ops allowed per shape) ----
    pub fn vconst(&mut self, bits: u128) -> Value {
        self.ins1(InstData::Vconst { bits: [bits as u64, (bits >> 64) as u64] }, Type::V128)
    }
    pub fn splat(&mut self, shape: VecShape, arg: Value) -> Value {
        self.ins1(InstData::Splat { shape, arg }, Type::V128)
    }
    pub fn extract_lane(&mut self, shape: VecShape, v: Value, lane: u8) -> Value {
        self.ins1(InstData::ExtractLane { shape, lane, arg: v }, shape.lane_ty())
    }
    pub fn insert_lane(&mut self, shape: VecShape, v: Value, lane: u8, x: Value) -> Value {
        self.ins1(InstData::InsertLane { shape, lane, args: [v, x] }, Type::V128)
    }
    pub fn vunary(&mut self, op: UnaryOp, shape: VecShape, arg: Value) -> Value {
        self.ins1(InstData::VUnary { op, shape, arg }, Type::V128)
    }
    pub fn vbinary(&mut self, op: BinaryOp, shape: VecShape, a: Value, b: Value) -> Value {
        self.ins1(InstData::VBinary { op, shape, args: [a, b] }, Type::V128)
    }
    pub fn vicmp(&mut self, cc: IntCC, shape: VecShape, a: Value, b: Value) -> Value {
        self.ins1(InstData::VIcmp { cc, shape, args: [a, b] }, Type::V128)
    }
    pub fn vfcmp(&mut self, cc: FloatCC, shape: VecShape, a: Value, b: Value) -> Value {
        self.ins1(InstData::VFcmp { cc, shape, args: [a, b] }, Type::V128)
    }
    pub fn vselect(&mut self, mask: Value, a: Value, b: Value) -> Value {
        self.ins1(InstData::VSelect { args: [mask, a, b] }, Type::V128)
    }
    pub fn shuffle(&mut self, a: Value, b: Value, idx: [u8; 16]) -> Value {
        self.ins1(InstData::Shuffle { args: [a, b], idx }, Type::V128)
    }
    /// Sign bit of every lane, lane 0 in bit 0, as an `i32`.
    pub fn vbitmask(&mut self, shape: VecShape, v: Value) -> Value {
        self.ins1(InstData::VBitmask { shape, arg: v }, Type::I32)
    }
    pub fn vreduce(&mut self, op: BinaryOp, shape: VecShape, v: Value) -> Value {
        self.ins1(InstData::VReduce { op, shape, arg: v }, shape.lane_ty())
    }
    /// Converts an integer to `ty` by sign/zero extension or truncation.
    pub fn int_cast(&mut self, v: Value, ty: Type, signed: bool) -> Value {
        let from = self.ty(v);
        match from.bits().cmp(&ty.bits()) {
            std::cmp::Ordering::Equal => v,
            std::cmp::Ordering::Less => self.unary(if signed { UnaryOp::Sext } else { UnaryOp::Uext }, ty, v),
            std::cmp::Ordering::Greater => self.unary(UnaryOp::Trunc, ty, v),
        }
    }
    pub fn load(&mut self, ty: Type, flags: MemFlags, addr: Value, offset: i32) -> Value {
        self.ins1(InstData::Load { ty, flags, addr, offset }, ty)
    }
    pub fn store(&mut self, flags: MemFlags, value: Value, addr: Value, offset: i32) {
        self.ins(InstData::Store { flags, value, addr, offset }, &[]);
    }
    pub fn variadic_start(&mut self) -> Value {
        self.ins1(InstData::VariadicStart, Type::PTR)
    }
    pub fn stack_addr(&mut self, slot: StackSlot, offset: i32) -> Value {
        self.ins1(InstData::StackAddr { slot, offset }, Type::PTR)
    }
    pub fn symbol_addr(&mut self, sym: Symbol, offset: i32) -> Value {
        self.ins1(InstData::SymbolAddr { sym, offset }, Type::PTR)
    }
    pub fn tls_addr(&mut self, data: DataId) -> Value {
        self.ins1(InstData::TlsAddr { data }, Type::PTR)
    }
    /// Direct call; `ret_tys` must match the callee's declared returns.
    pub fn call(&mut self, callee: FuncId, args: &[Value], ret_tys: &[Type]) -> Inst {
        let args = self.func.make_list(args);
        self.ins(InstData::Call { callee, args }, ret_tys)
    }
    pub fn call_indirect(&mut self, sig: SigRef, callee: Value, args: &[Value]) -> Inst {
        let ret_tys: SmallVec<[Type; 2]> = self.func.sigs[sig.index()].returns.iter().map(|p| p.ty).collect();
        let args = self.func.make_list(args);
        self.ins(InstData::CallIndirect { sig, callee, args }, &ret_tys)
    }
    pub fn memop(&mut self, kind: MemOpKind, dst: Value, src: Value, len: Value) {
        self.ins(InstData::MemOp { kind, args: [dst, src, len] }, &[]);
    }
    pub fn atomic_load(&mut self, ty: Type, order: AtomicOrdering, addr: Value) -> Value {
        self.ins1(InstData::AtomicLoad { ty, order, addr }, ty)
    }
    pub fn atomic_store(&mut self, order: AtomicOrdering, value: Value, addr: Value) {
        self.ins(InstData::AtomicStore { order, value, addr }, &[]);
    }
    pub fn atomic_rmw(&mut self, op: AtomicRmwOp, order: AtomicOrdering, addr: Value, value: Value) -> Value {
        let ty = self.ty(value);
        self.ins1(InstData::AtomicRmw { op, ty, order, addr, value }, ty)
    }
    pub fn atomic_cas(&mut self, order: AtomicOrdering, addr: Value, expected: Value, replacement: Value) -> Value {
        let ty = self.ty(expected);
        self.ins1(InstData::AtomicCas { ty, order, addr, expected, replacement }, ty)
    }
    pub fn fence(&mut self, order: AtomicOrdering) {
        self.ins(InstData::Fence { order }, &[]);
    }

    // ---------------------------------------------------------- terminators

    pub fn jump(&mut self, block: Block, args: &[Value]) {
        let dest = self.func.block_call(block, args);
        self.ins(InstData::Jump { dest }, &[]);
    }
    pub fn brif(&mut self, cond: Value, t: Block, targs: &[Value], e: Block, eargs: &[Value]) {
        let then_dest = self.func.block_call(t, targs);
        let else_dest = self.func.block_call(e, eargs);
        self.ins(InstData::Brif { cond, then_dest, else_dest }, &[]);
    }
    /// Multi-way branch on `arg`. Targets take no block arguments here;
    /// SSA variables flowing into them get params added automatically.
    pub fn switch(&mut self, arg: Value, cases: &[(u64, Block)], default: Block) {
        let cases = cases.iter().map(|&(v, b)| (v, BlockCall { block: b, args: ValueList::EMPTY })).collect();
        let table =
            self.func.create_switch(SwitchData { cases, default: BlockCall { block: default, args: ValueList::EMPTY } });
        self.ins(InstData::Switch { arg, table }, &[]);
    }
    /// Ends the block after its invoking call (see [`InstData::Invoke`]).
    pub fn invoke(&mut self, normal: Block, unwind: Block, catch: bool) {
        let normal = self.func.block_call(normal, &[]);
        let unwind = self.func.block_call(unwind, &[]);
        self.ins(InstData::Invoke { normal, unwind, catch }, &[]);
    }
    /// The exception pointer at the start of an unwind destination.
    pub fn landingpad(&mut self) -> Value {
        self.ins1(InstData::LandingPad, Type::PTR)
    }
    pub fn ret(&mut self, args: &[Value]) {
        let args = self.func.make_list(args);
        self.ins(InstData::Return { args }, &[]);
    }
    pub fn trap(&mut self, code: u16) {
        self.ins(InstData::Trap { code: TrapCode(code) }, &[]);
    }

    /// Finishes construction: seals remaining blocks and removes trivial
    /// block params created by SSA construction.
    pub fn finalize(mut self) {
        self.seal_all_blocks();
        // Unreachable blocks with no terminator get a trap so the function is well-formed.
        for b in self.func.layout.clone() {
            if self.func.terminator(b).is_none() {
                self.cur = Some(b);
                self.trap(0);
            }
        }
        remove_trivial_params(self.func);
        self.func.resolve_all_aliases();
    }
}

/// Removes block parameters whose incoming values are all the same value (or
/// the parameter itself), replacing them with that value. Iterates to a
/// fixpoint. Leaves the entry block untouched.
pub fn remove_trivial_params(func: &mut Function) {
    let entry = match func.entry_block() {
        Some(e) => e,
        None => return,
    };
    // incoming[block] = list of (branch inst, dest index)
    loop {
        let mut incoming: Vec<SmallVec<[(Inst, u32); 2]>> = vec![SmallVec::new(); func.blocks.len()];
        for &b in &func.layout {
            if let Some(t) = func.terminator(b) {
                let mut idx = 0u32;
                func.for_each_dest(t, |bc| {
                    incoming[bc.block.index()].push((t, idx));
                    idx += 1;
                });
            }
        }
        let mut changed = false;
        for bi in 0..func.layout.len() {
            let b = func.layout[bi];
            if b == entry || func.blocks[b.index()].params.is_empty() {
                continue;
            }
            let params = func.blocks[b.index()].params.clone();
            let mut keep = vec![true; params.len()];
            for (pi, &p) in params.iter().enumerate() {
                let mut same: Option<Value> = None;
                let mut trivial = true;
                for &(br, di) in &incoming[b.index()] {
                    let mut arg = None;
                    let mut i = 0;
                    func.for_each_dest(br, |bc| {
                        if i == di {
                            arg = Some(func.list(bc.args)[pi]);
                        }
                        i += 1;
                    });
                    let a = func.resolve(arg.unwrap());
                    if a == p || Some(a) == same {
                        continue;
                    }
                    if same.is_some() {
                        trivial = false;
                        break;
                    }
                    same = Some(a);
                }
                if trivial && let Some(s) = same {
                    func.replace_uses(p, s);
                    keep[pi] = false;
                }
            }
            if keep.iter().all(|&k| k) {
                continue;
            }
            changed = true;
            func.retain_block_params(b, &keep);
            for &(br, di) in &incoming[b.index()] {
                let mut i = 0;
                let mut old = None;
                func.for_each_dest(br, |bc| {
                    if i == di {
                        old = Some(bc.args);
                    }
                    i += 1;
                });
                let old = old.unwrap();
                let vals: SmallVec<[Value; 8]> = func
                    .list(old)
                    .iter()
                    .zip(&keep)
                    .filter(|&(_, &k)| k)
                    .map(|(&v, _)| v)
                    .collect();
                let new = func.make_list(&vals);
                let mut i = 0;
                func.for_each_dest_mut(br, |bc| {
                    if i == di {
                        bc.args = new;
                    }
                    i += 1;
                });
            }
        }
        if !changed {
            break;
        }
    }
}
