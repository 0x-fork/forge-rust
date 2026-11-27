//! Instruction combining: constant folding, algebraic identities,
//! canonicalization and strength reduction.
//!
//! Visits blocks in reverse post-order (definitions before uses, except
//! loop-carried block params) and rewrites each instruction until it is
//! stable. New instructions are inserted right before the one being
//! simplified. Float identities are limited to bit-exact ones (none beyond
//! constant folding): NaN payloads are preserved exactly.

use forge_ir::*;

use crate::fold;
use crate::magic::{self, UMagic};
use crate::util::*;
use crate::PassCtx;

enum Act {
    Keep,
    /// Replace the (single) result with this value and delete.
    Replace(Value),
    /// Replace both results (overflow ops) and delete.
    Replace2(Value, Value),
    /// Delete an instruction without results.
    Delete,
    /// Replace the instruction data (results unchanged) and retry.
    Rewrite(InstData),
}

struct Cx<'a> {
    f: &'a mut Function,
    out: &'a mut Vec<Inst>,
    decls: &'a ModuleDecls,
    /// `memcmp` calls whose result is only compared with zero.
    memcmp_eq: &'a [Inst],
}

impl Cx<'_> {
    fn konst(&mut self, ty: Type, bits: u128) -> Option<Value> {
        let (i, v) = make_const(self.f, ty, bits)?;
        self.out.push(i);
        Some(v)
    }
    fn vkonst(&mut self, bits: u128) -> Value {
        let (i, v) = make_vconst(self.f, bits);
        self.out.push(i);
        v
    }
    fn vc(&self, v: Value) -> Option<u128> {
        vconst_of(self.f, v)
    }
    fn ins(&mut self, d: InstData, ty: Type) -> Value {
        let (i, v) = make1(self.f, d, ty);
        self.out.push(i);
        v
    }
    fn bin(&mut self, op: BinaryOp, a: Value, b: Value) -> Value {
        let ty = self.f.value_type(a);
        self.ins(InstData::Binary { op, args: [a, b] }, ty)
    }
    fn bin_imm(&mut self, op: BinaryOp, a: Value, imm: u128) -> Option<Value> {
        let ty = self.f.value_type(a);
        let c = self.konst(ty, mask(ty, imm))?;
        Some(self.bin(op, a, c))
    }
    fn ty(&self, v: Value) -> Type {
        self.f.value_type(v)
    }
    fn ic(&self, v: Value) -> Option<u128> {
        iconst_of(self.f, v).map(|(_, b)| b)
    }
    fn def(&self, v: Value) -> Option<InstData> {
        self.f.value_inst_data(v).copied()
    }
}

pub fn run(f: &mut Function, cx: &PassCtx) -> bool {
    let a = crate::vecload::run(f) | crate::vecload::join_words(f);
    combine(f, cx.decls) | a
}

pub fn combine(f: &mut Function, decls: &ModuleDecls) -> bool {
    let ana = crate::util::analyses_rpo(f);
    let order = ana.rpo();
    let mut changed = remainder_zero_tests(f);
    if order.len() != f.layout.len() {
        // Unreachable blocks are dropped so every remaining use is visited
        // after its definition (RPO) and gets resolved below.
        let mut keep = BitSet::new(f.blocks.len());
        for b in order {
            keep.insert(b.index());
        }
        f.layout.retain(|b| keep.contains(b.index()));
        changed = true;
    }
    // Operands only need resolving once something has been replaced (passes
    // leave no aliased operands behind).
    let mut replaced = false;
    let mut out: Vec<Inst> = Vec::new();
    let memcmp_eq = memcmp_eq_only(f, decls);
    for &b in order {
        let mut old = std::mem::take(&mut f.blocks[b.index()].insts);
        out.clear();
        // `out` is the buffer of an earlier block: grow it once.
        out.reserve(old.len());
        for &inst in &old {
            if replaced {
                resolve_args(f, inst);
            }
            let mut iters = 0;
            loop {
                let act = {
                    let mut c = Cx { f, out: &mut out, decls, memcmp_eq: &memcmp_eq };
                    simplify(&mut c, inst)
                };
                match act {
                    Act::Keep => {
                        out.push(inst);
                        break;
                    }
                    Act::Replace(v) => {
                        let r = f.first_result(inst);
                        f.replace_uses(r, v);
                        changed = true;
                        replaced = true;
                        break;
                    }
                    Act::Replace2(a, b2) => {
                        let (r0, r1) = (f.result(inst, 0), f.result(inst, 1));
                        f.replace_uses(r0, a);
                        f.replace_uses(r1, b2);
                        changed = true;
                        replaced = true;
                        break;
                    }
                    Act::Delete => {
                        changed = true;
                        break;
                    }
                    Act::Rewrite(d) => {
                        f.insts[inst.index()] = d;
                        changed = true;
                        iters += 1;
                        if iters >= 8 {
                            out.push(inst);
                            break;
                        }
                    }
                }
            }
        }
        old.clear();
        f.blocks[b.index()].insts = std::mem::replace(&mut out, old);
    }
    changed
}

/// Recognize divisibility before the forward walk expands signed remainder
/// into division and subtraction. A power-of-two divisor divides both signs
/// exactly when the low bits are zero. Other uses keep the original remainder.
/// Leave direct truth tests alone: folding them before if-conversion changed
/// loop schedules and regressed cycles despite reducing instruction counts.
fn remainder_zero_tests(f: &mut Function) -> bool {
    let mut changed = false;
    for b in f.layout.clone() {
        let old = std::mem::take(&mut f.blocks[b.index()].insts);
        let mut out = Vec::with_capacity(old.len());
        for i in old {
            let tested = match *f.inst(i) {
                InstData::Icmp { cc: IntCC::Eq | IntCC::Ne, args: [a, z] } => {
                    if iconst_of(f, z).is_some_and(|(_, k)| k == 0) { Some(a) }
                    else if iconst_of(f, a).is_some_and(|(_, k)| k == 0) { Some(z) }
                    else { None }
                }
                _ => None,
            };
            if let Some(a) = tested
                && let Some(&InstData::Binary { op: op @ (BinaryOp::Srem | BinaryOp::Urem), args: [x, d] }) = f.value_inst_data(f.resolve(a))
                && let Some((ty, k)) = iconst_of(f, d)
                && ty.bits() <= 64
            {
                let divisor = if op == BinaryOp::Srem { sext(ty, k).unsigned_abs() } else { k };
                if divisor.is_power_of_two()
                    && let Some((ki, kv)) = make_const(f, ty, divisor - 1)
                {
                    let (mi, mv) = make1(f, InstData::Binary { op: BinaryOp::Band, args: [x, kv] }, ty);
                    out.extend([ki, mi]);
                    match &mut f.insts[i.index()] {
                        InstData::Icmp { args, .. } => {
                            for v in args { if *v == a { *v = mv; } }
                        }
                        _ => unreachable!(),
                    }
                    changed = true;
                }
            }
            out.push(i);
        }
        f.blocks[b.index()].insts = out;
    }
    changed
}

fn is_bool(f: &Function, v: Value) -> bool {
    matches!(f.value_inst_data(v), Some(InstData::Icmp { .. } | InstData::Fcmp { .. }))
        || (f.value_type(v) == Type::I8 && umax_of(f, v, 0) <= 1)
}

/// The bits of `v` that may be set.
fn possible_bits(f: &Function, v: Value, depth: u32) -> u128 {
    let ty = f.value_type(v);
    let full = mask(ty, u128::MAX);
    if !ty.is_int() {
        return u128::MAX;
    }
    if depth > 4 {
        return full;
    }
    let from_umax = |f: &Function| {
        let um = umax_of(f, v, depth);
        if um == 0 { 0 } else { (u128::MAX >> um.leading_zeros()) & full }
    };
    let Some(d) = f.value_inst_data(v) else { return full };
    match *d {
        InstData::Iconst { .. } => iconst_of(f, v).unwrap().1,
        InstData::Binary { op, args: [a, b] } => match op {
            BinaryOp::Band => possible_bits(f, a, depth + 1) & possible_bits(f, b, depth + 1),
            BinaryOp::Bor | BinaryOp::Bxor => possible_bits(f, a, depth + 1) | possible_bits(f, b, depth + 1),
            BinaryOp::Ishl => match iconst_of(f, b) {
                Some((_, s)) if s < ty.bits() as u128 => (possible_bits(f, a, depth + 1) << s) & full,
                _ => full,
            },
            BinaryOp::Ushr => match iconst_of(f, b) {
                Some((_, s)) if s < ty.bits() as u128 => possible_bits(f, a, depth + 1) >> s,
                _ => from_umax(f),
            },
            _ => from_umax(f),
        },
        // Extensions and truncations keep the bits of their operand (a
        // field masked when it was packed, read back through a narrower or
        // wider type).
        InstData::Unary { op: UnaryOp::Uext | UnaryOp::Trunc, arg, .. } => possible_bits(f, arg, depth + 1) & full,
        // The bits above the operand are copies of its sign bit.
        InstData::Unary { op: UnaryOp::Sext, arg, .. } => {
            let from = mask(f.value_type(arg), u128::MAX);
            let p = possible_bits(f, arg, depth + 1) & from;
            if p & (from ^ (from >> 1)) == 0 { p } else { p | (full & !from) }
        }
        InstData::Select { args: [a, b], .. } => (possible_bits(f, a, depth + 1) | possible_bits(f, b, depth + 1)) & full,
        _ => from_umax(f),
    }
}

/// What can stand for a value where only some of its bits are read.
enum Demanded {
    /// Nothing simpler than the value itself.
    Same,
    Val(Value),
    Const(u128),
}

/// A value or constant that agrees with `v` on the bits of `want`, found
/// by leaving out the `or`, `xor` and `and` operands that cannot change
/// those bits.
fn demanded(f: &Function, v: Value, want: u128, depth: u32) -> Demanded {
    let v = f.resolve(v);
    if let Some((_, k)) = iconst_of(f, v) {
        return Demanded::Const(k);
    }
    if !f.value_type(v).is_int() || depth > 6 {
        return Demanded::Same;
    }
    if possible_bits(f, v, 0) & want == 0 {
        return Demanded::Const(0);
    }
    let through = |x: Value| match demanded(f, x, want, depth + 1) {
        Demanded::Same => Demanded::Val(f.resolve(x)),
        d => d,
    };
    match f.value_inst_data(v) {
        Some(&InstData::Binary { op: BinaryOp::Bor | BinaryOp::Bxor, args: [x, y] }) => {
            if possible_bits(f, x, 0) & want == 0 {
                through(y)
            } else if possible_bits(f, y, 0) & want == 0 {
                through(x)
            } else {
                Demanded::Same
            }
        }
        Some(&InstData::Binary { op: BinaryOp::Band, args: [x, y] }) => {
            let keeps = |m: Value| iconst_of(f, m).is_some_and(|(_, k)| k & want == want);
            if keeps(y) {
                through(x)
            } else if keeps(x) {
                through(y)
            } else {
                Demanded::Same
            }
        }
        _ => Demanded::Same,
    }
}

/// An upper bound on the unsigned value of `v`.
pub fn umax_of(f: &Function, v: Value, depth: u32) -> u128 {
    umax_upto(f, v, depth, 4)
}

/// `umax_of` looking `limit` instructions deep.
pub fn umax_upto(f: &Function, v: Value, depth: u32, limit: u32) -> u128 {
    let umax_of = |f: &Function, v: Value, depth: u32| umax_upto(f, v, depth, limit);
    let ty = f.value_type(v);
    let full = mask(ty, u128::MAX);
    if ty.is_float() || depth > limit {
        return full;
    }
    let Some(d) = f.value_inst_data(v) else { return full };
    let r = match *d {
        InstData::Iconst { .. } => iconst_of(f, v).unwrap().1,
        InstData::Icmp { .. } | InstData::Fcmp { .. } => 1,
        InstData::VBitmask { shape, .. } => (1 << shape.lanes()) - 1,
        InstData::Load { flags, .. } if flags.contains(MemFlags::BOOL) => 1,
        // A narrowed value is at most what it was, and at most what the
        // narrow type holds (the `min` below): `(w >> 40) as u32` fits 24 bits.
        InstData::Unary { op: UnaryOp::Uext | UnaryOp::Trunc, arg, .. } => umax_of(f, arg, depth + 1),
        // Sign-extended from a value whose sign bit is clear: zero-extended.
        InstData::Unary { op: UnaryOp::Sext, arg, .. } => {
            let m = umax_of(f, arg, depth + 1);
            if m <= fold::signed_max_bits(f.value_type(arg)) { m } else { full }
        }
        InstData::Unary { op: UnaryOp::Clz | UnaryOp::Ctz | UnaryOp::Popcnt, ty, .. } => ty.bits() as u128,
        InstData::Binary { op, args: [a, b] } => match op {
            BinaryOp::Band => umax_of(f, a, depth + 1).min(umax_of(f, b, depth + 1)),
            BinaryOp::Umin => umax_of(f, a, depth + 1).min(umax_of(f, b, depth + 1)),
            BinaryOp::Urem => match iconst_of(f, b) {
                Some((_, c)) if c != 0 => (c - 1).min(umax_of(f, a, depth + 1)),
                _ => umax_of(f, a, depth + 1),
            },
            BinaryOp::Ushr => match iconst_of(f, b) {
                Some((_, c)) => umax_of(f, a, depth + 1) >> (c % ty.bits() as u128),
                None => umax_of(f, a, depth + 1),
            },
            BinaryOp::Ishl => match iconst_of(f, b) {
                Some((_, c)) if c < ty.bits() as u128 => {
                    let m = umax_of(f, a, depth + 1);
                    if m.leading_zeros() as u128 >= c + (128 - ty.bits() as u128) { m << c } else { full }
                }
                _ => full,
            },
            BinaryOp::Udiv => match iconst_of(f, b) {
                Some((_, c)) if c != 0 => umax_of(f, a, depth + 1) / c,
                _ => umax_of(f, a, depth + 1),
            },
            BinaryOp::Bor | BinaryOp::Bxor => {
                let m = umax_of(f, a, depth + 1).max(umax_of(f, b, depth + 1));
                if m == 0 { 0 } else { full >> (m.leading_zeros() - (128 - ty.bits())) }
            }
            BinaryOp::Iadd => {
                let (x, y) = (umax_of(f, a, depth + 1), umax_of(f, b, depth + 1));
                match x.checked_add(y) {
                    Some(s) if s <= full => s,
                    _ => full,
                }
            }
            _ => full,
        },
        InstData::Select { args: [a, b], .. } => umax_of(f, a, depth + 1).max(umax_of(f, b, depth + 1)),
        _ => full,
    };
    r.min(full)
}

fn simplify(c: &mut Cx, inst: Inst) -> Act {
    let d = *c.f.inst(inst);
    match d {
        InstData::Iconst { ty, imm } => {
            let canon = match const_data(ty, mask(ty, imm as i128 as u128)) {
                Some(InstData::Iconst { imm, .. }) => imm,
                _ => imm,
            };
            if canon != imm { Act::Rewrite(InstData::Iconst { ty, imm: canon }) } else { Act::Keep }
        }
        InstData::Unary { op, ty, arg } => simplify_unary(c, op, ty, arg),
        InstData::Binary { op, args } => simplify_binary(c, inst, op, args),
        InstData::Overflow { op, args } => simplify_overflow(c, op, args),
        InstData::Icmp { cc, args } => simplify_icmp(c, cc, args),
        InstData::Fcmp { cc, args: [a, b] } => {
            if let (Some((ty, x)), Some((_, y))) = (const_of(c.f, a), const_of(c.f, b))
                && let Some(v) = c.konst(Type::I8, fold::fcmp(cc, ty, x, y) as u128)
            {
                return Act::Replace(v);
            }
            Act::Keep
        }
        InstData::Select { cond, args: [a, b] } => simplify_select(c, cond, a, b),
        InstData::Load { ty, flags, addr, offset } => {
            if !flags.contains(MemFlags::VOLATILE)
                && let Some(v) = fold_const_load(c, ty, addr, offset)
            {
                return Act::Replace(v);
            }
            if let Some((base, off)) = fold_addr(c, addr, offset) {
                return Act::Rewrite(InstData::Load { ty, flags, addr: base, offset: off });
            }
            Act::Keep
        }
        InstData::Switch { arg, table } => simplify_switch(c, arg, table),
        InstData::Splat { .. }
        | InstData::ExtractLane { .. }
        | InstData::InsertLane { .. }
        | InstData::VUnary { .. }
        | InstData::VBinary { .. }
        | InstData::VIcmp { .. }
        | InstData::VFcmp { .. }
        | InstData::VSelect { .. }
        | InstData::Shuffle { .. }
        | InstData::VReduce { .. }
        | InstData::VBitmask { .. } => simplify_vector(c, d),
        InstData::Store { flags, value, addr, offset } => {
            if let Some((base, off)) = fold_addr(c, addr, offset) {
                return Act::Rewrite(InstData::Store { flags, value, addr: base, offset: off });
            }
            Act::Keep
        }
        InstData::CallIndirect { sig, callee, args } => {
            if let Some(InstData::SymbolAddr { sym: Symbol::Func(fid), offset: 0 }) = c.def(callee)
                && fid.index() < c.decls.funcs.len()
                && c.decls.func(fid).sig == c.f.sigs[sig.index()]
            {
                return Act::Rewrite(InstData::Call { callee: fid, args });
            }
            Act::Keep
        }
        InstData::Call { callee, args } => simplify_call(c, inst, callee, args),
        InstData::MemOp { kind, args: [dst, src, len] } => match c.ic(len) {
            Some(0) => Act::Delete,
            Some(n) if n <= MAX_MEMOP_INLINE => {
                if expand_memop(c, kind, dst, src, n as u64) { Act::Delete } else { Act::Keep }
            }
            _ => Act::Keep,
        },
        InstData::Brif { cond, then_dest, else_dest } => {
            if let Some(cv) = c.ic(cond) {
                return Act::Rewrite(InstData::Jump { dest: if cv != 0 { then_dest } else { else_dest } });
            }
            if known_nonzero(c.f, c.decls, cond) {
                return Act::Rewrite(InstData::Jump { dest: then_dest });
            }
            // brif on an Ordering: x != y.
            if let Some((x, y, _, vals)) = ord3(c.f, cond, 0)
                && vals[1] == 0
                && vals[0] != 0
                && vals[2] != 0
            {
                let ne = c.ins(InstData::Icmp { cc: IntCC::Ne, args: [x, y] }, Type::I8);
                return Act::Rewrite(InstData::Brif { cond: ne, then_dest, else_dest });
            }
            match c.def(cond) {
                Some(InstData::Icmp { cc: cc @ (IntCC::Ne | IntCC::Eq), args: [x, y] }) if c.ic(y) == Some(0) => {
                    let (t, e) = if cc == IntCC::Ne { (then_dest, else_dest) } else { (else_dest, then_dest) };
                    Act::Rewrite(InstData::Brif { cond: x, then_dest: t, else_dest: e })
                }
                Some(InstData::Unary { op: UnaryOp::Uext, arg, .. }) => {
                    Act::Rewrite(InstData::Brif { cond: arg, then_dest, else_dest })
                }
                Some(InstData::Select { cond: sc, args: [x, y] }) => {
                    // Truthiness of each arm: constants, or provably nonzero
                    // (e.g. `Option<&T>` = select(done, null, nonnull(p))).
                    let truth = |c: &Cx, v: Value, on_true: bool| match c.ic(v) {
                        Some(k) => Some(k != 0),
                        None => (known_nonzero(c.f, c.decls, v) || compare_at(c.f, sc, v, 0) == Some(!on_true)).then_some(true),
                    };
                    match (truth(c, x, true), truth(c, y, false)) {
                        (Some(p), Some(q)) if p != q => {
                            let (t, e) = if p { (then_dest, else_dest) } else { (else_dest, then_dest) };
                            Act::Rewrite(InstData::Brif { cond: sc, then_dest: t, else_dest: e })
                        }
                        _ => Act::Keep,
                    }
                }
                _ => Act::Keep,
            }
        }
        _ => Act::Keep,
    }
}

/// `memcmp`/`bcmp` of a constant length up to this many bytes, whose result
/// is only compared with zero, becomes loads + xor/or.
const MAX_MEMCMP_INLINE: u128 = 32;

fn simplify_call(c: &mut Cx, inst: Inst, callee: FuncId, args: ValueList) -> Act {
    // `alloc::alloc::alloc` calls this empty function of the allocator shim
    // before every `__rust_alloc`, only so that linking fails without the
    // shim. It does nothing at run time (LLVM drops it under LTO); the
    // allocation that follows still needs the allocator symbols at link time.
    if c.f.list(args).is_empty() && c.f.num_results(inst) == 0 && crate::heapfwd::callee_is(c.decls, callee, "__rust_no_alloc_shim_is_unstable_v2") {
        return Act::Delete;
    }
    // is_val_statically_known(x): true once x is a constant.
    if c.decls.funcs.get(callee.index()).is_some_and(|d| d.name.starts_with("__forge_is_constant") && d.linkage == Linkage::Import) {
        let known = c.f.list(args).first().is_some_and(|&a| {
            let a = c.f.resolve(a);
            const_of(c.f, a).is_some() || matches!(c.f.value_inst_data(a), Some(InstData::SymbolAddr { .. }))
        });
        if known && c.f.num_results(inst) == 1 {
            return c.konst(Type::I8, 1).map_or(Act::Keep, Act::Replace);
        }
        return Act::Keep;
    }
    let Some(d) = c.decls.funcs.get(callee.index()) else { return Act::Keep };
    let is_bcmp = d.name == "bcmp";
    if !(is_bcmp || d.name == "memcmp") || d.linkage != Linkage::Import || c.f.num_results(inst) != 1 {
        return Act::Keep;
    }
    let &[a, b, len] = c.f.list(args) else { return Act::Keep };
    let Some(n) = c.ic(len) else { return Act::Keep };
    if n > MAX_MEMCMP_INLINE {
        return Act::Keep;
    }
    let r = c.f.first_result(inst);
    let rty = c.ty(r);
    if n == 0 {
        return c.konst(rty, 0).map_or(Act::Keep, Act::Replace);
    }
    // memcmp's sign carries the ordering: only expand when every use asks
    // for (in)equality.
    if !is_bcmp && !c.memcmp_eq.contains(&inst) {
        return if n <= MAX_MEMCMP_ORDER_INLINE { memcmp_order(c, a, b, n as u32, rty) } else { Act::Keep };
    }
    let n = n as u32;
    let size = [8u32, 4, 2, 1].into_iter().find(|&s| s <= n).unwrap();
    let ty = Type::int(size * 8).unwrap();
    // Chunks of `size` bytes; the last one may overlap the previous.
    let mut offs: smallvec::SmallVec<[i32; 4]> = (0..n / size).map(|k| (k * size) as i32).collect();
    if !n.is_multiple_of(size) {
        offs.push((n - size) as i32);
    }
    let fl = MemFlags::default();
    let mut acc = None;
    for off in offs {
        let la = c.ins(InstData::Load { ty, flags: fl, addr: a, offset: off }, ty);
        let lb = c.ins(InstData::Load { ty, flags: fl, addr: b, offset: off }, ty);
        let x = c.bin(BinaryOp::Bxor, la, lb);
        acc = Some(match acc {
            None => x,
            Some(p) => c.bin(BinaryOp::Bor, p, x),
        });
    }
    let zero = c.konst(ty, 0).unwrap();
    let ne = c.ins(InstData::Icmp { cc: IntCC::Ne, args: [acc.unwrap(), zero] }, Type::I8);
    let v = if rty == Type::I8 { ne } else { c.ins(InstData::Unary { op: UnaryOp::Uext, ty: rty, arg: ne }, rty) };
    Act::Replace(v)
}

/// `memcmp` of a constant length up to this many bytes whose sign is used
/// (the `Ord` of a byte array: a UUID, a hash, a short key) becomes loads,
/// byte swaps and a three-way compare.
const MAX_MEMCMP_ORDER_INLINE: u128 = 16;

/// The ordering of two runs of `n` bytes (1 to 16), without a call nor a
/// branch: each run is read as one or two big-endian integers (the second
/// may overlap the first: the bytes they share are equal when it decides),
/// and the first pair that differs is compared, as `(x > y) - (x < y)`
/// (which [`ord3`] recognizes in the tests of the result).
fn memcmp_order(c: &mut Cx, a: Value, b: Value, n: u32, rty: Type) -> Act {
    if !rty.is_int() || rty.bits() < 8 {
        return Act::Keep;
    }
    let size = [8u32, 4, 2, 1].into_iter().find(|&s| s <= n).unwrap();
    // One chunk, two (the second ending at `n`), or too many for this form.
    let offs: smallvec::SmallVec<[i32; 2]> = match n {
        _ if n == size => smallvec::smallvec![0],
        _ if n <= 2 * size => smallvec::smallvec![0, (n - size) as i32],
        _ => return Act::Keep,
    };
    let ty = Type::int(size * 8).unwrap();
    let fl = MemFlags::default();
    let be = |c: &mut Cx, p: Value, off: i32| {
        let l = c.ins(InstData::Load { ty, flags: fl, addr: p, offset: off }, ty);
        if size == 1 { l } else { c.ins(InstData::Unary { op: UnaryOp::Bswap, ty, arg: l }, ty) }
    };
    let (mut x, mut y) = (be(c, a, offs[0]), be(c, b, offs[0]));
    if let Some(&off) = offs.get(1) {
        let (x1, y1) = (be(c, a, off), be(c, b, off));
        let ne = c.ins(InstData::Icmp { cc: IntCC::Ne, args: [x, y] }, Type::I8);
        x = c.ins(InstData::Select { cond: ne, args: [x, x1] }, ty);
        y = c.ins(InstData::Select { cond: ne, args: [y, y1] }, ty);
    }
    let gt = c.ins(InstData::Icmp { cc: IntCC::Ugt, args: [x, y] }, Type::I8);
    let lt = c.ins(InstData::Icmp { cc: IntCC::Ult, args: [x, y] }, Type::I8);
    let ext = |c: &mut Cx, v: Value| if rty == Type::I8 { v } else { c.ins(InstData::Unary { op: UnaryOp::Uext, ty: rty, arg: v }, rty) };
    let (gt, lt) = (ext(c, gt), ext(c, lt));
    Act::Replace(c.bin(BinaryOp::Isub, gt, lt))
}

/// `memcmp` calls (by any length) whose result is only used by `icmp eq/ne`
/// against zero or as a branch condition. Computed before combining: blocks are detached while
/// they are rewritten, so uses can't be scanned from inside `simplify`.
fn memcmp_eq_only(f: &Function, decls: &ModuleDecls) -> Vec<Inst> {
    let is_memcmp = |i: Inst| match f.inst(i) {
        InstData::Call { callee, .. } => decls.funcs.get(callee.index()).is_some_and(|d| d.name == "memcmp"),
        _ => false,
    };
    let mut calls: Vec<(Value, Inst, bool)> =
        f.layout_insts().filter(|&(_, i)| is_memcmp(i) && f.num_results(i) == 1).map(|(_, i)| (f.first_result(i), i, true)).collect();
    if calls.is_empty() {
        return Vec::new();
    }
    let is_zero = |v: Value| iconst_of(f, v).is_some_and(|(_, k)| k == 0);
    for (_, i) in f.layout_insts() {
        let ok_use = match *f.inst(i) {
            InstData::Icmp { cc: IntCC::Eq | IntCC::Ne, args: [x, y] } => {
                if is_zero(y) { Some(f.resolve(x)) } else if is_zero(x) { Some(f.resolve(y)) } else { None }
            }
            // Branch on truthiness (`brif (icmp ne r, 0)` is folded to this).
            InstData::Brif { cond, then_dest, else_dest } => {
                let c = f.resolve(cond);
                let in_args = [then_dest, else_dest].iter().any(|d| f.list(d.args).iter().any(|&a| f.resolve(a) == c));
                (!in_args).then_some(c)
            }
            _ => None,
        };
        f.for_each_arg(i, |v| {
            let v = f.resolve(v);
            if Some(v) != ok_use {
                for c in calls.iter_mut().filter(|c| c.0 == v) {
                    c.2 = false;
                }
            }
        });
    }
    calls.into_iter().filter(|c| c.2).map(|c| c.1).collect()
}

/// Constant-length memory operations up to this size become loads/stores.
const MAX_MEMOP_INLINE: u128 = 64;

/// Expands a small memcpy/memmove/memset between non-stack pointers (stack
/// slots are left to SROA, which chunks along their field layout).
fn expand_memop(c: &mut Cx, kind: MemOpKind, dst: Value, src: Value, len: u64) -> bool {
    use crate::alias::{Base, decompose};
    let is_slot = |c: &Cx, v: Value| matches!(decompose(c.f, v, 0).0, Base::Slot(_));
    if is_slot(c, dst) || (kind != MemOpKind::Set && is_slot(c, src)) {
        return false;
    }
    let mut chunks: smallvec::SmallVec<[(i32, Type); 8]> = smallvec::SmallVec::new();
    let mut p = 0u64;
    while p < len {
        let sz = [8u64, 4, 2, 1].into_iter().find(|&s| s <= len - p).unwrap();
        chunks.push((p as i32, Type::int(sz as u32 * 8).unwrap()));
        p += sz;
    }
    let fl = MemFlags::default();
    match kind {
        MemOpKind::Set => {
            let byte = src;
            let kb = c.ic(byte);
            for &(off, ty) in &chunks {
                let splat = (0..ty.bytes()).fold(0u128, |acc, _| (acc << 8) | 1);
                let v = match kb {
                    Some(k) => c.konst(ty, splat * k).unwrap(),
                    None if ty == Type::I8 => byte,
                    None => {
                        let e = c.ins(InstData::Unary { op: UnaryOp::Uext, ty, arg: byte }, ty);
                        let m = c.konst(ty, splat).unwrap();
                        c.bin(BinaryOp::Imul, e, m)
                    }
                };
                let si = c.f.make_inst(InstData::Store { flags: fl, value: v, addr: dst, offset: off }, &[]);
                c.out.push(si);
            }
        }
        MemOpKind::Copy | MemOpKind::Move => {
            let mut vals: smallvec::SmallVec<[Value; 8]> = smallvec::SmallVec::new();
            for &(off, ty) in &chunks {
                vals.push(c.ins(InstData::Load { ty, flags: fl, addr: src, offset: off }, ty));
            }
            for (&(off, _), &v) in chunks.iter().zip(&vals) {
                let si = c.f.make_inst(InstData::Store { flags: fl, value: v, addr: dst, offset: off }, &[]);
                c.out.push(si);
            }
        }
    }
    true
}

/// Loads from defined read-only data at a constant offset fold to the bytes
/// (or to a `symbol_addr` for a pointer-sized load of a relocation).
fn fold_const_load(c: &mut Cx, ty: Type, addr: Value, offset: i32) -> Option<Value> {
    let (base, off) = crate::alias::decompose(c.f, addr, offset as i64);
    let crate::alias::Base::Sym(Symbol::Data(d)) = base else { return None };
    let dd = c.decls.datas.get(d.index())?;
    if dd.kind != DataKind::ReadOnly || matches!(dd.linkage, Linkage::Import | Linkage::Weak) {
        return None;
    }
    let size = ty.bytes() as i64;
    if off < 0 || off + size > dd.bytes.len() as i64 {
        return None;
    }
    for r in &dd.relocs {
        let ro = r.offset as i64;
        if ro < off + size && off < ro + 8 {
            if ro == off && ty == Type::I64 {
                let offset = i32::try_from(r.addend).ok()?;
                return Some(c.ins(InstData::SymbolAddr { sym: r.target, offset }, Type::I64));
            }
            return None;
        }
    }
    let mut buf = [0u8; 16];
    buf[..size as usize].copy_from_slice(&dd.bytes[off as usize..(off + size) as usize]);
    let bits = u128::from_le_bytes(buf);
    if ty == Type::V128 {
        return (bits == 0 || bits == u128::MAX).then(|| c.vkonst(bits));
    }
    c.konst(ty, bits)
}

/// A switch can consume the guard or the unguarded value directly when
/// the constant arm and every live case agree on the default destination.
pub(crate) fn guarded_switch(f: &Function, arg: Value, table: SwitchRef) -> Option<InstData> {
    if let Some(InstData::Select { cond, args: arms }) = f.value_inst_data(arg).copied() {
        for (v, other, on_true) in [(arms[0], arms[1], true), (arms[1], arms[0], false)] {
            let Some((_, other)) = iconst_of(f, other) else { continue };
            let t = &f.switches[table.index()];
            // If only the constant arm can hit the single case, the
            // range check itself selects the destination.
            if let [(key, dest)] = t.cases.as_slice()
                && u128::from(*key) == other
                && compare_at(f, cond, v, other) == Some(!on_true)
            {
                let (then_dest, else_dest) = if on_true { (t.default, *dest) } else { (*dest, t.default) };
                return Some(InstData::Brif { cond, then_dest, else_dest });
            }
            // Outside the range the select gives the default. Switching
            // directly on v also gives the default there if every case
            // value implies the guard of the variable arm.
            if t.cases.len() <= 16
                && t.cases.iter().all(|&(k, _)| u128::from(k) != other && compare_at(f, cond, v, u128::from(k)) == Some(on_true))
            {
                return Some(InstData::Switch { arg: v, table });
            }
        }
    }
    None
}

fn simplify_switch(c: &mut Cx, arg: Value, table: SwitchRef) -> Act {
    let dest_for = |c: &Cx, k: u128| -> BlockCall {
        let t = &c.f.switches[table.index()];
        t.cases.iter().find(|(v, _)| *v as u128 == k).map_or(t.default, |(_, bc)| *bc)
    };
    if let Some(InstData::Select { cond, args: [x, y] }) = c.def(arg)
        && let (Some(kx), Some(ky)) = (c.ic(x), c.ic(y))
    {
        let (t, e) = (dest_for(c, kx), dest_for(c, ky));
        return Act::Rewrite(InstData::Brif { cond, then_dest: t, else_dest: e });
    }
    if let Some(term) = guarded_switch(c.f, arg, table) {
        return Act::Rewrite(term);
    }
    if umax_of(c.f, arg, 0) <= 1 {
        let (t, e) = (dest_for(c, 1), dest_for(c, 0));
        return Act::Rewrite(InstData::Brif { cond: arg, then_dest: t, else_dest: e });
    }
    if let Some(InstData::Unary { op: UnaryOp::Uext, arg: y, .. }) = c.def(arg) {
        let m = mask(c.ty(y), u128::MAX);
        c.f.switches[table.index()].cases.retain(|(v, _)| (*v as u128) <= m);
        return Act::Rewrite(InstData::Switch { arg: y, table });
    }
    Act::Keep
}

/// Folds `iadd base, const` and `stack_addr`/`symbol_addr` offsets into a
/// memory access offset.
fn fold_addr(c: &Cx, addr: Value, offset: i32) -> Option<(Value, i32)> {
    // Memory accesses don't need the non-null fact: look through it.
    if let Some(InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = c.def(addr) {
        return Some(fold_addr(c, arg, offset).unwrap_or((arg, offset)));
    }
    if let Some(InstData::Binary { op: BinaryOp::Iadd, args: [x, y] }) = c.def(addr)
        && let Some(k) = c.ic(y)
    {
        let o = (offset as i64).checked_add(k as u64 as i64)?;
        let o = i32::try_from(o).ok()?;
        return Some((x, o));
    }
    None
}

fn simplify_unary(c: &mut Cx, op: UnaryOp, ty: Type, arg: Value) -> Act {
    use UnaryOp::*;
    let from = c.ty(arg);
    if op == NonNull && known_nonzero(c.f, c.decls, arg) {
        return Act::Replace(arg);
    }
    if let Some((_, x)) = const_of(c.f, arg) {
        if let Some(r) = fold::unary(op, from, ty, x)
            && let Some(v) = c.konst(ty, r)
        {
            return Act::Replace(v);
        }
        return Act::Keep;
    }
    let Some(inner) = c.def(arg) else { return Act::Keep };
    match (op, inner) {
        (Ineg, InstData::Unary { op: Ineg, arg: y, .. })
        | (Bnot, InstData::Unary { op: Bnot, arg: y, .. })
        | (Fneg, InstData::Unary { op: Fneg, arg: y, .. }) => Act::Replace(y),
        // `-(x >>_u (w - 1))` broadcasts the sign bit (`x >>_s (w - 1)`).
        (Ineg, InstData::Binary { op: BinaryOp::Ushr, args: [x, k] })
            if ty.is_int() && c.ic(k) == Some((ty.bits() - 1) as u128) =>
        {
            Act::Rewrite(InstData::Binary { op: BinaryOp::Sshr, args: [x, k] })
        }
        (Bitcast, InstData::Unary { op: Bitcast, arg: y, .. }) if c.ty(y) == ty => Act::Replace(y),
        (Uext, InstData::Unary { op: Uext, arg: y, .. }) | (Sext, InstData::Unary { op: Uext, arg: y, .. }) => {
            Act::Rewrite(InstData::Unary { op: Uext, ty, arg: y })
        }
        (Sext, InstData::Unary { op: Sext, arg: y, .. }) => Act::Rewrite(InstData::Unary { op: Sext, ty, arg: y }),
        // Narrowed and widened again, and it fitted all along (a state id
        // taken out of a transition word: `(t >> 43) as u32 as usize`).
        (Uext, InstData::Unary { op: Trunc, arg: y, .. }) if c.ty(y) == ty && umax_of(c.f, y, 0) <= mask(from, u128::MAX) => {
            Act::Replace(y)
        }
        (Trunc, InstData::Unary { op: iop @ (Uext | Sext), arg: y, .. }) => {
            let yt = c.ty(y);
            if yt == ty {
                Act::Replace(y)
            } else if yt.bits() > ty.bits() {
                Act::Rewrite(InstData::Unary { op: Trunc, ty, arg: y })
            } else {
                Act::Rewrite(InstData::Unary { op: iop, ty, arg: y })
            }
        }
        (Trunc, InstData::Unary { op: Trunc, arg: y, .. }) => Act::Rewrite(InstData::Unary { op: Trunc, ty, arg: y }),
        // The high part: trunc ((x | y << k) >> k) is trunc y when x fits
        // in k bits and the result in the bits left.
        (Trunc, InstData::Binary { op: BinaryOp::Ushr, args: [w, k] }) => {
            if let Some(k) = c.ic(k)
                && k < from.bits() as u128
                && ty.bits() as u128 <= from.bits() as u128 - k
                && let Some(InstData::Binary { op: BinaryOp::Bor, args: [p, q] }) = c.def(w)
            {
                for (x, y) in [(p, q), (q, p)] {
                    if let Some(InstData::Binary { op: BinaryOp::Ishl, args: [hi, k2] }) = c.def(y)
                        && c.ic(k2) == Some(k)
                        && umax_of(c.f, x, 0) < (1u128 << k)
                    {
                        return Act::Rewrite(InstData::Unary { op: Trunc, ty, arg: hi });
                    }
                }
            }
            Act::Keep
        }
        // trunc of a value assembled from pieces: only the low piece counts.
        // Nothing below a left shift or a mask of the high bits.
        (Trunc, _) if ty.is_int() && ty.bits() <= 64 && c.ic(arg).is_none() && low_bits_zero(c, arg, ty.bits()) => {
            c.konst(ty, 0).map_or(Act::Keep, Act::Replace)
        }
        (Trunc, _) if ty.is_int() && ty.bits() <= 64 => match low_bits_source(c, arg, ty.bits(), 0) {
            Some(y) if c.ty(y) == ty => Act::Replace(y),
            Some(y) => Act::Rewrite(InstData::Unary { op: Trunc, ty, arg: y }),
            None => Act::Keep,
        },
        _ => Act::Keep,
    }
}

/// Whether the low `bits` bits of `v` are zero: a constant, a left shift by
/// at least `bits`, or a mask without low bits.
fn low_bits_zero(c: &Cx, v: Value, bits: u32) -> bool {
    let low = (1u128 << bits) - 1;
    if let Some(k) = c.ic(v) {
        return k & low == 0;
    }
    match c.def(v) {
        Some(InstData::Binary { op: BinaryOp::Ishl, args: [_, s] }) => {
            c.ic(s).is_some_and(|s| s >= bits as u128 && s < c.ty(v).bits() as u128)
        }
        Some(InstData::Binary { op: BinaryOp::Band, args: [x, y] }) => {
            c.ic(y).is_some_and(|k| k & low == 0) || c.ic(x).is_some_and(|k| k & low == 0)
        }
        _ => false,
    }
}

/// A value other than `v`, at least `bits` wide, with the same low `bits`
/// bits: looks through `or`/`xor` with values whose low bits are zero (an
/// SROA'd wide slot rebuilt as `lo | hi << 32`), masks that keep the low
/// bits, and extensions.
fn low_bits_source(c: &Cx, v: Value, bits: u32, depth: u32) -> Option<Value> {
    if depth > 4 {
        return None;
    }
    let low = (1u128 << bits) - 1;
    let next = match c.def(v)? {
        InstData::Binary { op: BinaryOp::Bor | BinaryOp::Bxor, args: [x, y] } => {
            if low_bits_zero(c, y, bits) {
                x
            } else if low_bits_zero(c, x, bits) {
                y
            } else {
                return None;
            }
        }
        InstData::Binary { op: BinaryOp::Band, args: [x, y] } => {
            if c.ic(y).is_some_and(|k| k & low == low) {
                x
            } else if c.ic(x).is_some_and(|k| k & low == low) {
                y
            } else {
                return None;
            }
        }
        InstData::Unary { op: UnaryOp::Uext | UnaryOp::Sext, arg: y, .. } if depth > 0 && c.ty(y).bits() >= bits => y,
        _ => return None,
    };
    Some(low_bits_source(c, next, bits, depth + 1).unwrap_or(next))
}

/// The value `a | b` puts back together from its two parts: `lo | hi << k`
/// is `x` when `lo` is the low `k` bits of `x` and `hi` has the bits above
/// them (a word split in halves by SROA or a piecewise copy and rebuilt
/// unchanged, also through a copy that sat 4 bytes off the words).
fn rejoined(c: &Cx, a: Value, b: Value) -> Option<Value> {
    let ty = c.ty(a);
    let w = ty.bits();
    if !ty.is_int() || w > 64 {
        return None;
    }
    for (lo, hi) in [(a, b), (b, a)] {
        let Some(InstData::Binary { op: BinaryOp::Ishl, args: [h, k] }) = c.def(hi) else { continue };
        let Some(k) = c.ic(k).filter(|&k| k > 0 && k < w as u128) else { continue };
        let k = k as u32;
        let Some(x) = low_part(c, lo, k) else { continue };
        if c.ty(x) == ty && shifted_part(c, h, k) == Some(x) {
            return Some(x);
        }
    }
    None
}

/// `x` when `v` is the low `k` bits of `x`, zero-extended: `uext (trunc x)`,
/// `x & mask`, or `(p | x << s) >> s` with `p` below `1 << s` and `s` the
/// bits above `k`.
fn low_part(c: &Cx, v: Value, k: u32) -> Option<Value> {
    let w = c.ty(v).bits();
    let x = match c.def(v)? {
        InstData::Unary { op: UnaryOp::Uext, arg: t, .. } if c.ty(t).bits() == k => match c.def(t)? {
            InstData::Unary { op: UnaryOp::Trunc, arg: x, .. } => x,
            _ => return None,
        },
        InstData::Binary { op: BinaryOp::Band, args: [x, m] } if c.ic(m) == Some((1u128 << k) - 1) => x,
        InstData::Binary { op: BinaryOp::Ushr, args: [o, s] } if c.ic(s) == Some((w - k) as u128) => {
            let InstData::Binary { op: BinaryOp::Bor, args: [p, q] } = c.def(o)? else { return None };
            let mut found = None;
            for (p, q) in [(p, q), (q, p)] {
                if let Some(InstData::Binary { op: BinaryOp::Ishl, args: [x, s2] }) = c.def(q)
                    && c.ic(s2) == Some((w - k) as u128)
                    && umax_of(c.f, p, 0) < 1u128 << (w - k)
                {
                    found = Some(x);
                    break;
                }
            }
            found?
        }
        _ => return None,
    };
    Some(c.f.resolve(x))
}

/// `x` when the low bits of `h` that a left shift by `k` keeps are those of
/// `x >> k`.
fn shifted_part(c: &Cx, h: Value, k: u32) -> Option<Value> {
    let w = c.ty(h).bits();
    let mut src = h;
    if let Some(InstData::Unary { op: UnaryOp::Uext, arg: t, .. }) = c.def(src)
        && c.ty(t).bits() >= w - k
        && let Some(InstData::Unary { op: UnaryOp::Trunc, arg: y, .. }) = c.def(t)
        && c.ty(y).bits() == w
    {
        src = y;
    }
    for cand in [Some(src), low_bits_source(c, src, w - k, 0)].into_iter().flatten() {
        if let Some(InstData::Binary { op: BinaryOp::Ushr, args: [x, k2] }) = c.def(cand)
            && c.ic(k2) == Some(k as u128)
        {
            return Some(c.f.resolve(x));
        }
    }
    None
}

fn simplify_binary(c: &mut Cx, _inst: Inst, op: BinaryOp, [a, b]: [Value; 2]) -> Act {
    use BinaryOp::*;
    let ty = c.ty(a);
    let ca = const_of(c.f, a).map(|x| x.1);
    let cb = const_of(c.f, b).map(|x| x.1);
    if let (Some(x), Some(y)) = (ca, cb) {
        if let Some(r) = fold::binary(op, ty, x, y)
            && let Some(v) = c.konst(ty, r)
        {
            return Act::Replace(v);
        }
        return Act::Keep;
    }
    if op.is_float() {
        // x * 2.0 is exactly x + x, and an add has a shorter latency.
        if op == Fmul {
            let two = match ty {
                Type::F64 => Some(2.0f64.to_bits() as u128),
                Type::F32 => Some(2.0f32.to_bits() as u128),
                _ => None,
            };
            if two.is_some() && cb == two {
                return Act::Rewrite(InstData::Binary { op: Fadd, args: [a, a] });
            }
            if two.is_some() && ca == two {
                return Act::Rewrite(InstData::Binary { op: Fadd, args: [b, b] });
            }
        }
        return Act::Keep;
    }
    let w = ty.bits();
    let all = mask(ty, u128::MAX);
    // Canonicalize constants to the right.
    if op.is_commutative() && ca.is_some() {
        return Act::Rewrite(InstData::Binary { op, args: [b, a] });
    }
    let zero = |c: &mut Cx| c.konst(ty, 0).map_or(Act::Keep, Act::Replace);
    if op == Band
        && let Some(act) = band_of_compares(c, a, b)
    {
        return act;
    }
    if a == b {
        match op {
            Isub | Bxor => return zero(c),
            Band | Bor | Smin | Smax | Umin | Umax => return Act::Replace(a),
            Udiv | Sdiv => return c.konst(ty, 1).map_or(Act::Keep, Act::Replace),
            Urem | Srem => return zero(c),
            _ => {}
        }
    }
    if let Some(k) = ca {
        // Non-commutative op with a constant left operand.
        match op {
            Isub if k == 0 => return Act::Rewrite(InstData::Unary { op: UnaryOp::Ineg, ty, arg: b }),
            Ishl | Ushr | Sshr | Rotl | Rotr if k == 0 => return Act::Replace(a),
            Sshr | Rotl | Rotr if k == all => return Act::Replace(a),
            Udiv | Urem | Sdiv | Srem if k == 0 => return Act::Replace(a),
            _ => {}
        }
    }
    // Shift amounts are taken modulo the width: `x >> (y & (w - 1))` is
    // `x >> y`.
    if matches!(op, Ishl | Ushr | Sshr | Rotl | Rotr)
        && matches!(w, 32 | 64)
        && let Some(InstData::Binary { op: Band, args: [y, m] }) = c.def(b)
        && let Some(k) = c.ic(m)
        && k & (w as u128 - 1) == w as u128 - 1
        && c.f.value_type(y) == c.f.value_type(b)
    {
        return Act::Rewrite(InstData::Binary { op, args: [a, y] });
    }
    // Patterns on the defining instructions.
    let da = c.def(a);
    let db = c.def(b);
    // Fields of one word put back together: `x & k1 | x & k2` is
    // `x & (k1 | k2)`, also with another field in between (`x & k1 |
    // (y | x & k2)`: a word of bitfields rebuilt with one field replaced).
    if op == Bor
        && let Some(x) = rejoined(c, a, b)
    {
        return Act::Replace(x);
    }
    if op == Bor {
        for (p, q) in [(a, b), (b, a)] {
            let Some(InstData::Binary { op: Band, args: [x, k1] }) = c.def(p) else { continue };
            let Some(k1) = c.ic(k1) else { continue };
            let x = c.f.resolve(x);
            let same_word = |c: &Cx, v: Value| match c.def(v) {
                Some(InstData::Binary { op: Band, args: [x2, k2] }) if c.f.resolve(x2) == x => c.ic(k2),
                _ => None,
            };
            if let Some(k2) = same_word(c, q) {
                return c.konst(ty, k1 | k2).map_or(Act::Keep, |kv| Act::Rewrite(InstData::Binary { op: Band, args: [x, kv] }));
            }
            let Some(InstData::Binary { op: Bor, args: [r, s] }) = c.def(q) else { continue };
            for (m, y) in [(r, s), (s, r)] {
                if let Some(k2) = same_word(c, m) {
                    let Some(kv) = c.konst(ty, k1 | k2) else { return Act::Keep };
                    let masked = c.bin(Band, x, kv);
                    return Act::Rewrite(InstData::Binary { op: Bor, args: [y, masked] });
                }
            }
        }
    }
    // The low bits of a slot address follow from the slot's alignment
    // (`fmt::Arguments` tags the low bit of the pointer to its pieces).
    if op == Band
        && let Some(k) = cb
        && let Some(InstData::StackAddr { slot, offset }) = da
    {
        let align = c.f.slots[slot.index()].align.max(1) as u128;
        if align.is_power_of_two() && k < align {
            return c.konst(ty, offset as i64 as u128 & k).map_or(Act::Keep, Act::Replace);
        }
    }
    match (op, da, db) {
        (Iadd, _, Some(InstData::Unary { op: UnaryOp::Ineg, arg: y, .. })) => {
            return Act::Rewrite(InstData::Binary { op: Isub, args: [a, y] });
        }
        (Iadd, Some(InstData::Unary { op: UnaryOp::Ineg, arg: x, .. }), _) => {
            return Act::Rewrite(InstData::Binary { op: Isub, args: [b, x] });
        }
        (Isub, _, Some(InstData::Unary { op: UnaryOp::Ineg, arg: y, .. })) => {
            return Act::Rewrite(InstData::Binary { op: Iadd, args: [a, y] });
        }
        (Isub, Some(InstData::Binary { op: Iadd, args: [x, y] }), _) if y == b => return Act::Replace(x),
        (Isub, Some(InstData::Binary { op: Iadd, args: [x, y] }), _) if x == b => return Act::Replace(y),
        (Isub, _, Some(InstData::Binary { op: Iadd, args: [x, y] })) if x == a => {
            return Act::Rewrite(InstData::Unary { op: UnaryOp::Ineg, ty, arg: y });
        }
        (Iadd, Some(InstData::Binary { op: Isub, args: [x, y] }), _) if y == b => return Act::Replace(x),
        (Iadd, _, Some(InstData::Binary { op: Isub, args: [x, y] })) if y == a => return Act::Replace(x),
        // (x - y) - (x - w)  =>  w - y
        (Isub, Some(InstData::Binary { op: Isub, args: [x, y] }), Some(InstData::Binary { op: Isub, args: [z, w] }))
            if c.f.resolve(x) == c.f.resolve(z) =>
        {
            return Act::Rewrite(InstData::Binary { op: Isub, args: [w, y] });
        }
        (Isub, Some(InstData::Binary { op: Isub, args: [x, y] }), _) if x == b => {
            return Act::Rewrite(InstData::Unary { op: UnaryOp::Ineg, ty, arg: y });
        }
        // (x + k)*n - x*n  =>  k*n   (exact in wrapping arithmetic; slice
        // lengths like `&v[i*n..(i+1)*n]`), same for shifts.
        (Isub, Some(InstData::Binary { op: op1 @ (Imul | Ishl), args: [p, q] }), Some(InstData::Binary { op: op2, args: [r, t] }))
            if op1 == op2 =>
        {
            let pairs: &[(Value, Value, Value, Value)] =
                if op1 == Imul { &[(p, q, r, t), (q, p, r, t), (p, q, t, r), (q, p, t, r)] } else { &[(p, q, r, t)] };
            for &(x1, n1, x2, n2) in pairs {
                if n1 != n2 {
                    continue;
                }
                if let Some(d) = const_diff(c, x1, x2) {
                    // result = op1(d, n)
                    let Some(dv) = c.konst(ty, d) else { break };
                    return Act::Rewrite(InstData::Binary { op: op1, args: if op1 == Imul { [n1, dv] } else { [dv, n1] } });
                }
            }
        }
        _ => {}
    }
    let Some(k) = cb else { return Act::Keep };
    let sk = sext(ty, k);
    match op {
        Iadd => {
            if k == 0 {
                return Act::Replace(a);
            }
            let ko = k as u64 as i64;
            match da {
                Some(InstData::StackAddr { slot, offset }) => {
                    if let Some(o) = i32::try_from(offset as i64 + ko).ok().filter(|_| ko.unsigned_abs() < 1 << 31) {
                        return Act::Rewrite(InstData::StackAddr { slot, offset: o });
                    }
                }
                Some(InstData::SymbolAddr { sym, offset }) => {
                    if let Some(o) = i32::try_from(offset as i64 + ko).ok().filter(|_| ko.unsigned_abs() < 1 << 31) {
                        return Act::Rewrite(InstData::SymbolAddr { sym, offset: o });
                    }
                }
                _ => {}
            }
            if let Some(InstData::Binary { op: Iadd, args: [x, y] }) = da
                && let Some(k1) = c.ic(y)
                && let Some(v) = c.konst(ty, k.wrapping_add(k1))
            {
                return Act::Rewrite(InstData::Binary { op: Iadd, args: [x, v] });
            }
            // nonnull(x + k1) + k  =>  x + (k1 + k): pointer steps of an
            // unrolled slice iteration (`ptr.add(1)` is `nonnull(p + 1)`).
            if let Some(InstData::Unary { op: UnaryOp::NonNull, arg, .. }) = da
                && let Some(InstData::Binary { op: Iadd, args: [x, y] }) = c.def(arg)
                && let Some(k1) = c.ic(y)
                && let Some(v) = c.konst(ty, k.wrapping_add(k1))
            {
                return Act::Rewrite(InstData::Binary { op: Iadd, args: [x, v] });
            }
            if let Some(InstData::Binary { op: Isub, args: [x, y] }) = da {
                // ((x + c) - y) - c and (x - (y + c)) + c both give
                // x - y, also when an increment of a slice index wraps.
                if let Some(InstData::Binary { op: Iadd, args: [base, offset] }) = c.def(x)
                    && c.ic(offset) == Some(mask(ty, k.wrapping_neg()))
                {
                    return Act::Rewrite(InstData::Binary { op: Isub, args: [base, y] });
                }
                if let Some(InstData::Binary { op: Iadd, args: [base, offset] }) = c.def(y)
                    && c.ic(offset) == Some(k)
                {
                    return Act::Rewrite(InstData::Binary { op: Isub, args: [x, base] });
                }
                // (k1 - y) + k  =>  (k1 + k) - y
                if let Some(k1) = c.ic(x)
                    && let Some(v) = c.konst(ty, k.wrapping_add(k1))
                {
                    return Act::Rewrite(InstData::Binary { op: Isub, args: [v, y] });
                }
            }
            Act::Keep
        }
        Isub => {
            if k == 0 {
                return Act::Replace(a);
            }
            match c.konst(ty, k.wrapping_neg()) {
                Some(v) => Act::Rewrite(InstData::Binary { op: Iadd, args: [a, v] }),
                None => Act::Keep,
            }
        }
        Imul => {
            if k == 0 {
                return Act::Replace(b);
            }
            if k == 1 {
                return Act::Replace(a);
            }
            if k == all {
                return Act::Rewrite(InstData::Unary { op: UnaryOp::Ineg, ty, arg: a });
            }
            if k.is_power_of_two() {
                return c
                    .konst(ty, k.trailing_zeros() as u128)
                    .map_or(Act::Keep, |s| Act::Rewrite(InstData::Binary { op: Ishl, args: [a, s] }));
            }
            if let Some(InstData::Binary { op: Imul, args: [x, y] }) = da
                && let Some(k1) = c.ic(y)
                && let Some(v) = c.konst(ty, k.wrapping_mul(k1))
            {
                return Act::Rewrite(InstData::Binary { op: Imul, args: [x, v] });
            }
            if let Some(InstData::Binary { op: Ishl, args: [x, y] }) = da
                && let Some(s) = c.ic(y)
                && let Some(v) = c.konst(ty, k.wrapping_shl(s as u32 % w))
            {
                return Act::Rewrite(InstData::Binary { op: Imul, args: [x, v] });
            }
            Act::Keep
        }
        Band => {
            if k == 0 {
                return Act::Replace(b);
            }
            if k == all {
                return Act::Replace(a);
            }
            let um = umax_of(c.f, a, 0);
            let mut maybe = if um == 0 { 0 } else { u128::MAX >> um.leading_zeros() };
            // A left shift leaves zeros below (a payload packed above its
            // tag byte, masked again when the word is taken apart).
            if let Some(InstData::Binary { op: Ishl, args: [_, s] }) = da
                && let Some(s) = c.ic(s)
                && s < w as u128
            {
                maybe &= all << s;
            }
            // The bits masks, shifts, extensions and selects leave (a field
            // masked when it was packed and masked again when read back,
            // through a narrower type: `(w >> 40) as u32 & 0xff_ffff`).
            maybe &= possible_bits(c.f, a, 0);
            if maybe & !k == 0 {
                // `a` only has bits inside the mask.
                return Act::Replace(a);
            }
            // The mask keeps none of the bits an arithmetic shift fills with
            // the sign: a logical shift gives the same bits, and `(x >> s) &
            // m` is then one bitfield extract (`ubfx`), not `asr` + `and`.
            if let Some(InstData::Binary { op: Sshr, args: [x, s] }) = da
                && let Some(n) = c.ic(s)
                && n > 0
                && n < w as u128
                && k & !(all >> n) == 0
            {
                let u = c.bin(Ushr, x, s);
                return Act::Rewrite(InstData::Binary { op: Band, args: [u, b] });
            }
            // Only the bits of the mask are read: what `a` ors in or masks
            // off elsewhere is skipped (a 32-bit field put into a word
            // piece by piece, then taken out again).
            match demanded(c.f, a, k, 0) {
                Demanded::Val(x) if c.ty(x) == ty => return Act::Rewrite(InstData::Binary { op, args: [x, b] }),
                Demanded::Const(v) => {
                    if let Some(v) = c.konst(ty, v & k) {
                        return Act::Replace(v);
                    }
                }
                _ => {}
            }
            reassoc_bitop(c, op, a, k, da)
        }
        Bor => {
            if k == 0 {
                return Act::Replace(a);
            }
            if k == all {
                return Act::Replace(b);
            }
            reassoc_bitop(c, op, a, k, da)
        }
        Bxor => {
            if k == 0 {
                return Act::Replace(a);
            }
            if k == all {
                return Act::Rewrite(InstData::Unary { op: UnaryOp::Bnot, ty, arg: a });
            }
            if k == 1 {
                // Boolean not of a comparison: invert the comparison.
                match da {
                    Some(InstData::Icmp { cc, args }) => {
                        return Act::Rewrite(InstData::Icmp { cc: cc.inverse(), args });
                    }
                    Some(InstData::Fcmp { cc, args }) => {
                        let inv = match cc {
                            FloatCC::Eq => Some(FloatCC::Ne),
                            FloatCC::Ne => Some(FloatCC::Eq),
                            FloatCC::Ord => Some(FloatCC::Uno),
                            FloatCC::Uno => Some(FloatCC::Ord),
                            _ => None,
                        };
                        if let Some(cc) = inv {
                            return Act::Rewrite(InstData::Fcmp { cc, args });
                        }
                    }
                    _ => {}
                }
            }
            reassoc_bitop(c, op, a, k, da)
        }
        Ishl | Ushr | Sshr | Rotl | Rotr => {
            let amt = k % w as u128;
            if amt == 0 {
                return Act::Replace(a);
            }
            if amt != k {
                return c.konst(ty, amt).map_or(Act::Keep, |v| Act::Rewrite(InstData::Binary { op, args: [a, v] }));
            }
            // `(x << k) >> k` is `x` when the shift pushes nothing out, and
            // otherwise the low bits of `x`: one mask, not two shifts.
            if op == Ushr
                && let Some(InstData::Binary { op: Ishl, args: [x, y] }) = da
                && c.ic(y) == Some(amt)
            {
                if umax_of(c.f, x, 0) <= all >> amt {
                    return Act::Replace(x);
                }
                if let Some(m) = c.konst(ty, all >> amt) {
                    return Act::Rewrite(InstData::Binary { op: Band, args: [x, m] });
                }
            }
            if matches!(op, Ishl | Ushr) {
                if let Some(InstData::Binary { op: op2, args: [x, y] }) = da
                    && op2 == op
                    && let Some(k1) = c.ic(y)
                {
                    let k1 = k1 % w as u128;
                    let tot = k1 + amt;
                    if tot >= w as u128 {
                        return zero(c);
                    }
                    if let Some(v) = c.konst(ty, tot) {
                        return Act::Rewrite(InstData::Binary { op, args: [x, v] });
                    }
                }
                if op == Ushr && umax_of(c.f, a, 0) >> amt == 0 {
                    return zero(c);
                }
            }
            if op == Sshr
                && let Some(InstData::Binary { op: Sshr, args: [x, y] }) = da
                && let Some(k1) = c.ic(y)
            {
                let tot = ((k1 % w as u128) + amt).min(w as u128 - 1);
                if let Some(v) = c.konst(ty, tot) {
                    return Act::Rewrite(InstData::Binary { op, args: [x, v] });
                }
            }
            // Only the bits the shift keeps are read: an `or`/`xor` operand
            // without such bits, or a mask that keeps them all, is left out
            // (`(x & 0xff) << 56`, `(lo | hi << 32) >> 32`).
            if matches!(op, Ishl | Ushr | Sshr) {
                let want = if op == Ishl { all >> amt } else { all & (all << amt) };
                match demanded(c.f, a, want, 0) {
                    Demanded::Val(x) if c.ty(x) == ty && x != c.f.resolve(a) => {
                        return Act::Rewrite(InstData::Binary { op, args: [x, b] });
                    }
                    Demanded::Const(v) => {
                        if let Some(r) = fold::binary(op, ty, v, amt)
                            && let Some(v) = c.konst(ty, r)
                        {
                            return Act::Replace(v);
                        }
                    }
                    _ => {}
                }
            }
            Act::Keep
        }
        Udiv => {
            if k == 1 {
                return Act::Replace(a);
            }
            if k == 0 {
                return Act::Keep;
            }
            if k.is_power_of_two() {
                return c
                    .konst(ty, k.trailing_zeros() as u128)
                    .map_or(Act::Keep, |s| Act::Rewrite(InstData::Binary { op: Ushr, args: [a, s] }));
            }
            if umax_of(c.f, a, 0) < k {
                return zero(c);
            }
            match udiv_const(c, a, k) {
                Some(q) => Act::Replace(q),
                None => Act::Keep,
            }
        }
        Urem => {
            if k == 1 {
                return zero(c);
            }
            if k == 0 {
                return Act::Keep;
            }
            if k.is_power_of_two() {
                return c.konst(ty, k - 1).map_or(Act::Keep, |m| Act::Rewrite(InstData::Binary { op: Band, args: [a, m] }));
            }
            if umax_of(c.f, a, 0) < k {
                return Act::Replace(a);
            }
            match udiv_const(c, a, k) {
                Some(q) => {
                    let Some(kv) = c.konst(ty, k) else { return Act::Keep };
                    let p = c.bin(Imul, q, kv);
                    Act::Rewrite(InstData::Binary { op: Isub, args: [a, p] })
                }
                None => Act::Keep,
            }
        }
        Sdiv => {
            if sk == 1 {
                return Act::Replace(a);
            }
            if sk == -1 {
                return Act::Rewrite(InstData::Unary { op: UnaryOp::Ineg, ty, arg: a });
            }
            if k == 0 {
                return Act::Keep;
            }
            match sdiv_const(c, a, sk) {
                Some(q) => Act::Replace(q),
                None => Act::Keep,
            }
        }
        Srem => {
            if sk == 1 || sk == -1 {
                return zero(c);
            }
            if k == 0 {
                return Act::Keep;
            }
            let Some(q) = sdiv_const(c, a, sk) else { return Act::Keep };
            let p = if sk.unsigned_abs().is_power_of_two() {
                let Some(s) = c.konst(ty, sk.unsigned_abs().trailing_zeros() as u128) else { return Act::Keep };
                let t = c.bin(Ishl, q, s);
                if sk < 0 { c.ins(InstData::Unary { op: UnaryOp::Ineg, ty, arg: t }, ty) } else { t }
            } else {
                let Some(kv) = c.konst(ty, k) else { return Act::Keep };
                c.bin(Imul, q, kv)
            };
            Act::Rewrite(InstData::Binary { op: Isub, args: [a, p] })
        }
        Umin => {
            if k == 0 {
                return Act::Replace(b);
            }
            if k == all || umax_of(c.f, a, 0) <= k {
                return Act::Replace(a);
            }
            Act::Keep
        }
        Umax => {
            if k == 0 {
                return Act::Replace(a);
            }
            if k == all || umax_of(c.f, a, 0) <= k {
                return Act::Replace(b);
            }
            Act::Keep
        }
        Smin => {
            if k == fold::signed_min_bits(ty) {
                return Act::Replace(b);
            }
            if k == fold::signed_max_bits(ty) {
                return Act::Replace(a);
            }
            Act::Keep
        }
        Smax => {
            if k == fold::signed_max_bits(ty) {
                return Act::Replace(b);
            }
            if k == fold::signed_min_bits(ty) {
                return Act::Replace(a);
            }
            Act::Keep
        }
        Umulhi | Smulhi => {
            if k == 0 {
                return Act::Replace(b);
            }
            if op == Umulhi && k == 1 {
                return zero(c);
            }
            Act::Keep
        }
        _ => Act::Keep,
    }
}

/// If `a - b` is a known constant (`a = b + k`, `b = a + k`, both constants).
fn const_diff(c: &Cx, a: Value, b: Value) -> Option<u128> {
    if a == b {
        return Some(0);
    }
    let ty = c.ty(a);
    if let (Some(x), Some(y)) = (c.ic(a), c.ic(b)) {
        return Some(mask(ty, x.wrapping_sub(y)));
    }
    if let Some(InstData::Binary { op: BinaryOp::Iadd, args: [x, k] }) = c.def(a)
        && x == b
    {
        return c.ic(k);
    }
    if let Some(InstData::Binary { op: BinaryOp::Iadd, args: [x, k] }) = c.def(b)
        && x == a
    {
        return c.ic(k).map(|k| mask(ty, k.wrapping_neg()));
    }
    None
}

fn reassoc_bitop(c: &mut Cx, op: BinaryOp, _a: Value, k: u128, da: Option<InstData>) -> Act {
    if let Some(InstData::Binary { op: op2, args: [x, y] }) = da
        && op2 == op
        && let Some(k1) = c.ic(y)
    {
        let ty = c.ty(x);
        let r = match op {
            BinaryOp::Band => k & k1,
            BinaryOp::Bor => k | k1,
            _ => k ^ k1,
        };
        if let Some(v) = c.konst(ty, r) {
            return Act::Rewrite(InstData::Binary { op, args: [x, v] });
        }
    }
    Act::Keep
}

/// `a / k` (unsigned, k not a power of two, k > 1) via multiply-high.
fn udiv_const(c: &mut Cx, a: Value, k: u128) -> Option<Value> {
    let ty = c.ty(a);
    let w = ty.bits();
    if w == 128 {
        return None;
    }
    if k > (1u128 << (w - 1)) {
        // Quotient is 0 or 1.
        let kv = c.konst(ty, k)?;
        let cmp = c.ins(InstData::Icmp { cc: IntCC::Uge, args: [a, kv] }, Type::I8);
        return Some(if ty == Type::I8 { cmp } else { c.ins(InstData::Unary { op: UnaryOp::Uext, ty, arg: cmp }, ty) });
    }
    if w < 32 {
        // Widen to i32 and use the i32 sequence with a narrow input range.
        let x = c.ins(InstData::Unary { op: UnaryOp::Uext, ty: Type::I32, arg: a }, Type::I32);
        let q = udiv_magic(c, x, k as u64, 32, w)?;
        return Some(c.ins(InstData::Unary { op: UnaryOp::Trunc, ty, arg: q }, ty));
    }
    let bits = w.min(umax_bits(c.f, a));
    udiv_magic(c, a, k as u64, w, bits)
}

fn umax_bits(f: &Function, v: Value) -> u32 {
    let m = umax_of(f, v, 0);
    128 - m.leading_zeros()
}

fn udiv_magic(c: &mut Cx, x: Value, k: u64, n: u32, input_bits: u32) -> Option<Value> {
    use BinaryOp::*;
    match magic::unsigned(k, n, input_bits.max(1)) {
        UMagic::Simple { pre, m, post } => {
            let x1 = if pre > 0 { c.bin_imm(Ushr, x, pre as u128)? } else { x };
            let mv = c.konst(c.ty(x), m)?;
            let h = c.bin(Umulhi, x1, mv);
            if post > 0 { c.bin_imm(Ushr, h, post as u128) } else { Some(h) }
        }
        UMagic::Add { m, post } => {
            let mv = c.konst(c.ty(x), m)?;
            let t = c.bin(Umulhi, x, mv);
            let d = c.bin(Isub, x, t);
            let d1 = c.bin_imm(Ushr, d, 1)?;
            let s = c.bin(Iadd, d1, t);
            if post > 0 { c.bin_imm(Ushr, s, post as u128) } else { Some(s) }
        }
    }
}

/// `a / k` (signed, |k| >= 2).
fn sdiv_const(c: &mut Cx, a: Value, k: i128) -> Option<Value> {
    use BinaryOp::*;
    let ty = c.ty(a);
    let w = ty.bits();
    if w == 128 {
        return None;
    }
    let ak = k.unsigned_abs();
    if ak.is_power_of_two() {
        let s = ak.trailing_zeros();
        if s >= w {
            return None;
        }
        // q = (a + ((a >>s (w-1)) >>u (w-s))) >>s s
        let sign = c.bin_imm(Sshr, a, (w - 1) as u128)?;
        let bias = c.bin_imm(Ushr, sign, (w - s) as u128)?;
        let t = c.bin(Iadd, a, bias);
        let q = c.bin_imm(Sshr, t, s as u128)?;
        return Some(if k < 0 { c.ins(InstData::Unary { op: UnaryOp::Ineg, ty, arg: q }, ty) } else { q });
    }
    if w < 32 {
        let x = c.ins(InstData::Unary { op: UnaryOp::Sext, ty: Type::I32, arg: a }, Type::I32);
        let q = sdiv_magic(c, x, k as i64, 32)?;
        return Some(c.ins(InstData::Unary { op: UnaryOp::Trunc, ty, arg: q }, ty));
    }
    sdiv_magic(c, a, k as i64, w)
}

fn sdiv_magic(c: &mut Cx, x: Value, k: i64, n: u32) -> Option<Value> {
    use BinaryOp::*;
    let ty = c.ty(x);
    let (m, s) = magic::signed(k, n);
    let ms = sext(ty, m);
    let mv = c.konst(ty, m)?;
    let mut q = c.bin(Smulhi, x, mv);
    if k > 0 && ms < 0 {
        q = c.bin(Iadd, q, x);
    }
    if k < 0 && ms > 0 {
        q = c.bin(Isub, q, x);
    }
    if s > 0 {
        q = c.bin_imm(Sshr, q, s as u128)?;
    }
    let t = c.bin_imm(Ushr, q, (n - 1) as u128)?;
    Some(c.bin(Iadd, q, t))
}

fn simplify_overflow(c: &mut Cx, op: OverflowOp, [a, b]: [Value; 2]) -> Act {
    use OverflowOp::*;
    let ty = c.ty(a);
    let (ca, cb) = (c.ic(a), c.ic(b));
    if let (Some(x), Some(y)) = (ca, cb) {
        let (r, o) = fold::overflow(op, ty, x, y);
        if let (Some(v), Some(fl)) = (c.konst(ty, r), c.konst(Type::I8, o as u128)) {
            return Act::Replace2(v, fl);
        }
        return Act::Keep;
    }
    let commutative = matches!(op, Uadd | Sadd | Umul | Smul);
    if commutative && ca.is_some() {
        return Act::Rewrite(InstData::Overflow { op, args: [b, a] });
    }
    if let Some(k) = cb {
        let keep = match op {
            Uadd | Sadd | Usub | Ssub => k == 0,
            Umul | Smul => k == 1,
        };
        if keep && let Some(z) = c.konst(Type::I8, 0) {
            return Act::Replace2(a, z);
        }
        if matches!(op, Umul | Smul)
            && k == 0
            && let Some(z) = c.konst(Type::I8, 0)
        {
            return Act::Replace2(b, z);
        }
        // `x * 2^n`, unsigned (`Layout::array::<T>(len)`, a capacity times
        // the size of an element): a shift, and it overflows when one of
        // the top `n` bits of `x` is set. No multiplication, no high half.
        if op == Umul && k.is_power_of_two() && ty.is_int() && ty.bits() <= 64 {
            let (n, bits) = (k.trailing_zeros(), ty.bits());
            if n >= 1
                && n < bits
                && let (Some(p), Some(hi), Some(z)) =
                    (c.bin_imm(BinaryOp::Ishl, a, n as u128), c.bin_imm(BinaryOp::Ushr, a, (bits - n) as u128), c.konst(ty, 0))
            {
                let o = c.ins(InstData::Icmp { cc: IntCC::Ne, args: [hi, z] }, Type::I8);
                return Act::Replace2(p, o);
            }
        }
    }
    Act::Keep
}

/// `v` is a three-way comparison `(x > y) - (x < y)` (an `Ordering`),
/// possibly extended or truncated: returns `x`, `y`, whether the compares
/// are signed, and `v`'s bits for Less, Equal, Greater.
pub(crate) fn ord3(f: &Function, v: Value, depth: u32) -> Option<(Value, Value, bool, [u128; 3])> {
    let v = f.resolve(v);
    let d = f.value_inst_data(v)?;
    match *d {
        InstData::Unary { op: op @ (UnaryOp::Sext | UnaryOp::Uext | UnaryOp::Trunc), ty, arg } if depth < 4 => {
            let from = f.value_type(arg);
            let (x, y, s, vals) = ord3(f, arg, depth + 1)?;
            let m = |k: u128| fold::unary(op, from, ty, k);
            Some((x, y, s, [m(vals[0])?, m(vals[1])?, m(vals[2])?]))
        }
        InstData::Binary { op: BinaryOp::Isub, args: [p, q] } => {
            let ty = f.value_type(v);
            if !ty.is_int() {
                return None;
            }
            // Each side: icmp (possibly zero-extended).
            let cmp = |w: Value| -> Option<(IntCC, Value, Value)> {
                let w = f.resolve(w);
                match *f.value_inst_data(w)? {
                    InstData::Icmp { cc, args: [a, b] } => Some((cc, f.resolve(a), f.resolve(b))),
                    InstData::Unary { op: UnaryOp::Uext, arg, .. } => match *f.value_inst_data(f.resolve(arg))? {
                        InstData::Icmp { cc, args: [a, b] } => Some((cc, f.resolve(a), f.resolve(b))),
                        _ => None,
                    },
                    _ => None,
                }
            };
            let (c1, a1, b1) = cmp(p)?;
            let (mut c2, a2, b2) = cmp(q)?;
            if (a2, b2) == (b1, a1) {
                c2 = c2.swap();
            } else if (a2, b2) != (a1, b1) {
                return None;
            }
            let k = |x: i64| mask(ty, x as i128 as u128);
            match (c1, c2) {
                (IntCC::Sgt, IntCC::Slt) | (IntCC::Ugt, IntCC::Ult) => Some((a1, b1, c1.is_signed(), [k(-1), k(0), k(1)])),
                (IntCC::Slt, IntCC::Sgt) | (IntCC::Ult, IntCC::Ugt) => Some((a1, b1, c1.is_signed(), [k(1), k(0), k(-1)])),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Value of `v` if it is an i128 constant expression (constants combined
/// with `bor`/`band`/`bxor`/`ishl`/`ushr`/`iadd`: wide constants are built
/// that way since `iconst` holds 64 bits).
fn const128(f: &Function, v: Value, depth: u32) -> Option<u128> {
    if depth > 8 {
        return None;
    }
    let v = f.resolve(v);
    if let Some((_, k)) = const_of(f, v) {
        return Some(k);
    }
    let InstData::Binary { op, args: [a, b] } = *f.value_inst_data(v)? else { return None };
    let ty = f.value_type(v);
    let (x, y) = (const128(f, a, depth + 1)?, const128(f, b, depth + 1)?);
    fold::binary(op, ty, x, y)
}

/// `icmp cc t, k` for a three-way comparison `t` (see [`ord3`]): a
/// constant, or the compare of its operands.
fn ord_cmp(f: &Function, t: Value, cc: IntCC, k: u128, ty: Type) -> Option<Result<bool, InstData>> {
    ord_test(f, t, |v| fold::icmp(cc, ty, v, k))
}

/// A test `p` of the value of a three-way comparison `t` (see [`ord3`]):
/// a constant, or the compare of its operands.
pub(crate) fn ord_test(f: &Function, t: Value, p: impl Fn(u128) -> bool) -> Option<Result<bool, InstData>> {
    let (x, y, signed, vals) = ord3(f, t, 0)?;
    let r = vals.map(p);
    let s = signed;
    let new_cc = match r {
        [a, b, d] if a == b && b == d => return Some(Ok(a)),
        [true, false, false] => if s { IntCC::Slt } else { IntCC::Ult },
        [false, false, true] => if s { IntCC::Sgt } else { IntCC::Ugt },
        [true, true, false] => if s { IntCC::Sle } else { IntCC::Ule },
        [false, true, true] => if s { IntCC::Sge } else { IntCC::Uge },
        [false, true, false] => IntCC::Eq,
        [true, false, true] => IntCC::Ne,
        _ => return None,
    };
    Some(Err(InstData::Icmp { cc: new_cc, args: [x, y] }))
}

fn simplify_icmp(c: &mut Cx, cc: IntCC, [a, b]: [Value; 2]) -> Act {
    let ty = c.ty(a);
    let ca = c.ic(a);
    let cb = c.ic(b);
    let res = |c: &mut Cx, x: bool| c.konst(Type::I8, x as u128).map_or(Act::Keep, Act::Replace);
    if let (Some(x), Some(y)) = (ca, cb) {
        return res(c, fold::icmp(cc, ty, x, y));
    }
    // (x ^ y) ==/!= 0  =>  x ==/!= y
    if matches!(cc, IntCC::Eq | IntCC::Ne)
        && cb == Some(0)
        && let Some(&InstData::Binary { op: BinaryOp::Bxor, args: [x, y] }) = c.f.value_inst_data(c.f.resolve(a))
    {
        return Act::Rewrite(InstData::Icmp { cc, args: [x, y] });
    }
    // `(C & (1 << x)) ==/!= 0` on i128 with a constant C (an
    // ASCII class bitmap, `unicode-ident`'s ASCII_CONTINUE): test the bit in
    // the right 64-bit half.
    if ty == Type::I128 && matches!(cc, IntCC::Eq | IntCC::Ne) && (ca == Some(0) || cb == Some(0)) {
        let t = if cb == Some(0) { a } else { b };
        if let Some(&InstData::Binary { op: BinaryOp::Band, args: [p, q] }) = c.f.value_inst_data(c.f.resolve(t)) {
            for (m, sh) in [(p, q), (q, p)] {
                let Some(k) = const128(c.f, m, 0) else { continue };
                let Some(&InstData::Binary { op: BinaryOp::Ishl, args: [one, x] }) = c.f.value_inst_data(c.f.resolve(sh)) else { continue };
                // (Shift amounts are taken modulo 128.)
                if c.ic(one) != Some(1) {
                    continue;
                }
                let x64 = c.ins(InstData::Unary { op: UnaryOp::Trunc, ty: Type::I64, arg: x }, Type::I64);
                let (Some(lo), Some(hi), Some(c64), Some(c63), Some(one64)) = (
                    c.konst(Type::I64, k & u64::MAX as u128),
                    c.konst(Type::I64, k >> 64),
                    c.konst(Type::I64, 64),
                    c.konst(Type::I64, 63),
                    c.konst(Type::I64, 1),
                ) else {
                    continue;
                };
                let b6 = c.bin(BinaryOp::Band, x64, c64);
                let Some(z0) = c.konst(Type::I64, 0) else { continue };
                let up = c.ins(InstData::Icmp { cc: IntCC::Ne, args: [b6, z0] }, Type::I8);
                let half = c.ins(InstData::Select { cond: up, args: [hi, lo] }, Type::I64);
                let s6 = c.bin(BinaryOp::Band, x64, c63);
                let sh2 = c.bin(BinaryOp::Ushr, half, s6);
                let bit = c.bin(BinaryOp::Band, sh2, one64);
                let Some(z) = c.konst(Type::I64, 0) else { continue };
                return Act::Rewrite(InstData::Icmp { cc, args: [bit, z] });
            }
        }
    }
    // A three-way comparison against a constant: compare the operands; a
    // select between such values (or constants): compare each arm.
    for (t, k, cc2) in [(a, cb, cc), (b, ca, cc.swap())] {
        let Some(k) = k else { continue };
        if let Some(r) = ord_cmp(c.f, t, cc2, k, ty) {
            return match r {
                Ok(x) => res(c, x),
                Err(d) => Act::Rewrite(d),
            };
        }
        let Some(&InstData::Select { cond, args: [p, q] }) = c.f.value_inst_data(c.f.resolve(t)) else { continue };
        let (rp, rq) = (ord_cmp(c.f, p, cc2, k, ty), ord_cmp(c.f, q, cc2, k, ty));
        let arm = |c: &mut Cx, v: Value, r: Option<Result<bool, InstData>>| -> Option<Value> {
            match r {
                Some(Ok(x)) => c.konst(Type::I8, x as u128),
                Some(Err(d)) => Some(c.ins(d, Type::I8)),
                None => {
                    let x = c.ic(v)?;
                    c.konst(Type::I8, fold::icmp(cc2, ty, x, k) as u128)
                }
            }
        };
        if rp.is_none() && rq.is_none() {
            continue;
        }
        if (rp.is_none() && c.ic(p).is_none()) || (rq.is_none() && c.ic(q).is_none()) {
            continue;
        }
        let (Some(ip), Some(iq)) = (arm(c, p, rp), arm(c, q, rq)) else { continue };
        return Act::Rewrite(InstData::Select { cond, args: [ip, iq] });
    }
    if a == b {
        return res(c, matches!(cc, IntCC::Eq | IntCC::Ule | IntCC::Uge | IntCC::Sle | IntCC::Sge));
    }
    // Two addresses into the same symbol (`symbol_addr @s+k`, through
    // constant adds): equality is decided by the offsets.
    if matches!(cc, IntCC::Eq | IntCC::Ne) && ty == Type::I64 {
        let (ba, oa) = crate::alias::decompose(c.f, a, 0);
        let (bb, ob) = crate::alias::decompose(c.f, b, 0);
        if let (crate::alias::Base::Sym(x), crate::alias::Base::Sym(y)) = (ba, bb)
            && x == y
        {
            return res(c, (oa == ob) == (cc == IntCC::Eq));
        }
    }
    // `x - k > x` holds only when the subtraction wraps: `x < k` (the
    // start `len - k` of a slice tested against `len`: a test of `len`
    // above then decides it). Not the wrap test of a sum, `x + k < x`:
    // that one is an `adds` and a branch.
    if ca.is_none() && cb.is_none() && ty.is_int() && ty != Type::I128 && matches!(cc, IntCC::Ugt | IntCC::Ule | IntCC::Ult | IntCC::Uge) {
        for (sum, x, cc) in [(a, b, cc), (b, a, cc.swap())] {
            if let Some(InstData::Binary { op: BinaryOp::Iadd, args: [p, q] }) = c.def(c.f.resolve(sum))
                && c.f.resolve(p) == c.f.resolve(x)
                && let Some(k) = c.ic(q)
                && k > fold::signed_max_bits(ty)
            {
                // No wrap is `x >= -k`; with it the "sum" is above `x`.
                let wraps = matches!(cc, IntCC::Ugt | IntCC::Uge);
                if let Some(kv) = c.konst(ty, mask(ty, k.wrapping_neg())) {
                    return Act::Rewrite(InstData::Icmp { cc: if wraps { IntCC::Ult } else { IntCC::Uge }, args: [x, kv] });
                }
            }
        }
    }
    if ca.is_some() {
        return Act::Rewrite(InstData::Icmp { cc: cc.swap(), args: [b, a] });
    }
    let Some(k) = cb else { return Act::Keep };
    if k == 0 && known_nonzero(c.f, c.decls, a) {
        match cc {
            IntCC::Eq | IntCC::Ule => return res(c, false),
            IntCC::Ne | IntCC::Ugt => return res(c, true),
            _ => {}
        }
    }
    let all = mask(ty, u128::MAX);
    let smin = fold::signed_min_bits(ty);
    let smax = fold::signed_max_bits(ty);
    // Trivially true/false comparisons against the type's extremes.
    match (cc, k) {
        (IntCC::Ult, 0) => return res(c, false),
        (IntCC::Ugt, _) if k == all => return res(c, false),
        (IntCC::Uge, 0) => return res(c, true),
        (IntCC::Ule, _) if k == all => return res(c, true),
        (IntCC::Slt, _) if k == smin => return res(c, false),
        (IntCC::Sge, _) if k == smin => return res(c, true),
        (IntCC::Sle, _) if k == smax => return res(c, true),
        (IntCC::Sgt, _) if k == smax => return res(c, false),
        _ => {}
    }
    // Range facts.
    let um = umax_of(c.f, a, 0);
    match cc {
        IntCC::Ult if um < k => return res(c, true),
        IntCC::Ule if um <= k => return res(c, true),
        IntCC::Uge if um < k => return res(c, false),
        IntCC::Ugt if um <= k => return res(c, false),
        IntCC::Eq if um < k => return res(c, false),
        IntCC::Ne if um < k => return res(c, true),
        _ => {}
    }
    // Canonical forms.
    match (cc, k) {
        (IntCC::Ult, 1) | (IntCC::Ule, 0) => {
            if let Some(z) = c.konst(ty, 0) {
                return Act::Rewrite(InstData::Icmp { cc: IntCC::Eq, args: [a, z] });
            }
        }
        (IntCC::Ugt, 0) | (IntCC::Uge, 1) => {
            if let Some(z) = c.konst(ty, 0) {
                return Act::Rewrite(InstData::Icmp { cc: IntCC::Ne, args: [a, z] });
            }
        }
        _ => {}
    }
    if matches!(cc, IntCC::Eq | IntCC::Ne) && ty.is_int() {
        let maybe = possible_bits(c.f, a, 0);
        // A bit of `k` that `a` cannot have: never equal (`x & 0xf0 == 1`).
        if k & !maybe != 0 {
            return res(c, cc == IntCC::Ne);
        }
    }
    if matches!(cc, IntCC::Eq | IntCC::Ne) {
        let da = c.def(a);
        // Boolean producers compared with 0/1.
        if is_bool(c.f, a) && (k == 0 || k == 1) {
            let same = (cc == IntCC::Ne) == (k == 0);
            if same {
                return Act::Replace(a);
            }
            match da {
                Some(InstData::Icmp { cc: icc, args }) => {
                    return Act::Rewrite(InstData::Icmp { cc: icc.inverse(), args });
                }
                Some(InstData::Fcmp { cc: fcc, args }) => {
                    let inv = match fcc {
                        FloatCC::Eq => Some(FloatCC::Ne),
                        FloatCC::Ne => Some(FloatCC::Eq),
                        FloatCC::Ord => Some(FloatCC::Uno),
                        FloatCC::Uno => Some(FloatCC::Ord),
                        _ => None,
                    };
                    if let Some(inv) = inv {
                        return Act::Rewrite(InstData::Fcmp { cc: inv, args });
                    }
                }
                _ => {}
            }
        }
        match da {
            Some(InstData::Unary { op: UnaryOp::Uext, arg: y, .. }) => {
                let yt = c.ty(y);
                if k > mask(yt, u128::MAX) {
                    return res(c, cc == IntCC::Ne);
                }
                if let Some(kv) = c.konst(yt, k) {
                    return Act::Rewrite(InstData::Icmp { cc, args: [y, kv] });
                }
            }
            Some(InstData::Binary { op: BinaryOp::Iadd, args: [x, y] }) => {
                if let Some(k1) = c.ic(y)
                    && let Some(kv) = c.konst(ty, k.wrapping_sub(k1))
                {
                    return Act::Rewrite(InstData::Icmp { cc, args: [x, kv] });
                }
            }
            Some(InstData::Binary { op: BinaryOp::Bxor, args: [x, y] }) => {
                if let Some(k1) = c.ic(y)
                    && let Some(kv) = c.konst(ty, k ^ k1)
                {
                    return Act::Rewrite(InstData::Icmp { cc, args: [x, kv] });
                }
            }
            // Niche-decoded discriminants: (c ? x : k2) == k with k2 != k
            // is c && x == k (and the mirrored form).
            Some(InstData::Select { cond, args: [x, y] }) => {
                let arm = match (c.ic(x), c.ic(y)) {
                    (_, Some(k2)) if k2 != k => Some((cond, x, false)),
                    (Some(k1), _) if k1 != k => Some((cond, y, true)),
                    _ => None,
                };
                if let Some((cond, v, negate)) = arm {
                    let kv = c.konst(ty, k).unwrap();
                    let e = c.ins(InstData::Icmp { cc: IntCC::Eq, args: [v, kv] }, Type::I8);
                    let cond = if negate {
                        let z = c.konst(c.ty(cond), 0).unwrap();
                        c.ins(InstData::Icmp { cc: IntCC::Eq, args: [cond, z] }, Type::I8)
                    } else if !is_bool(c.f, cond) {
                        let z = c.konst(c.ty(cond), 0).unwrap();
                        c.ins(InstData::Icmp { cc: IntCC::Ne, args: [cond, z] }, Type::I8)
                    } else {
                        cond
                    };
                    let both = c.bin(BinaryOp::Band, cond, e);
                    if cc == IntCC::Eq {
                        return Act::Replace(both);
                    }
                    let z = c.konst(Type::I8, 0).unwrap();
                    return Act::Rewrite(InstData::Icmp { cc: IntCC::Eq, args: [both, z] });
                }
            }
            _ => {}
        }
    }
    Act::Keep
}

/// Evaluate a comparison when `v == k`. If both expressions are offsets
/// of the same integer, the substitution holds modulo that integer's width.
/// In a decoded niche tag, e.g. `(x-9 <= 2) ? x-8 : 0`, substituting 8
/// proves that the true arm cannot be zero.
fn compare_at(f: &Function, cmp: Value, v: Value, k: u128) -> Option<bool> {
    let InstData::Icmp { cc, args: [x, y] } = *f.value_inst_data(cmp)? else { return None };
    let (x, cc, bound) = match iconst_of(f, y) {
        Some((_, k)) => (x, cc, k),
        None => (y, cc.swap(), iconst_of(f, x)?.1),
    };
    let split = |v| match f.value_inst_data(v).copied() {
        Some(InstData::Binary { op: BinaryOp::Iadd, args: [p, q] }) => iconst_of(f, q).map_or((v, 0), |(_, off)| (p, off)),
        _ => (v, 0),
    };
    let (xb, xo) = split(x);
    let (vb, vo) = if xb == v { (v, 0) } else { split(v) };
    if vb != xb { return None; }
    let ty = f.value_type(x);
    Some(fold::icmp(cc, ty, mask(ty, k.wrapping_sub(vo).wrapping_add(xo)), bound))
}

/// `x == k` and-ed with another compare of `x` (or of `x + k1`) against a
/// constant: the other compare is decided by `x == k`.
fn band_of_compares(c: &mut Cx, a: Value, b: Value) -> Option<Act> {
    let cmp = |c: &Cx, v: Value| match c.def(v) {
        Some(InstData::Icmp { cc, args: [x, y] }) => c.ic(y).map(|k| (cc, x, k)),
        _ => None,
    };
    let (ea, eb) = (cmp(c, a)?, cmp(c, b)?);
    for ((cc1, x1, k1), keep) in [(ea, a), (eb, b)] {
        if cc1 != IntCC::Eq {
            continue;
        }
        let cmp = if keep == a { b } else { a };
        if let Some(matches) = compare_at(c.f, cmp, x1, k1) {
            return Some(if matches {
                Act::Replace(keep)
            } else {
                c.konst(Type::I8, 0).map_or(Act::Keep, Act::Replace)
            });
        }
    }
    None
}

/// `v` is nonzero exactly when bit `k` of `x` is set: `x & (1 << k)`,
/// `(x >> s) & (1 << j)` (k = s + j), or such a 0/1 value compared with 1
/// (or anything of the kind compared with 0).
fn tested_bit(c: &Cx, v: Value) -> Option<(Value, u32)> {
    let mut t = v;
    if let Some(InstData::Icmp { cc, args: [p, q] }) = c.def(t) {
        let (p, q) = if c.ic(p).is_some() { (q, p) } else { (p, q) };
        let k = c.ic(q)?;
        match cc {
            IntCC::Eq if k == 1 && umax_of(c.f, p, 0) <= 1 => t = p,
            IntCC::Ne if k == 0 => t = p,
            _ => return None,
        }
    }
    let InstData::Binary { op: BinaryOp::Band, args: [u, m] } = c.def(t)? else { return None };
    let (u, m) = if c.ic(u).is_some() { (m, u) } else { (u, m) };
    let m = c.ic(m)?;
    if !m.is_power_of_two() {
        return None;
    }
    let bit = m.trailing_zeros();
    if let Some(InstData::Binary { op: BinaryOp::Ushr, args: [x, s] }) = c.def(u)
        && let Some(s) = c.ic(s)
        && s + (bit as u128) < c.ty(x).bits() as u128
    {
        return Some((c.f.resolve(x), bit + s as u32));
    }
    Some((c.f.resolve(u), bit))
}

fn simplify_select(c: &mut Cx, cond: Value, a: Value, b: Value) -> Act {
    let ty = c.ty(a);
    if let Some(k) = c.ic(cond) {
        return Act::Replace(if k != 0 { a } else { b });
    }
    if a == b {
        return Act::Replace(a);
    }
    // `x != y ? x < y : false` is `x < y`: the arm taken when the operands
    // are equal is what the other arm's compare of them gives then (the
    // last step of `a.cmp(b) == Less` on a key of several fields).
    if let Some(InstData::Icmp { cc: ec @ (IntCC::Ne | IntCC::Eq), args: [x, y] }) = c.def(cond) {
        let (on_eq, other) = if ec == IntCC::Eq { (a, b) } else { (b, a) };
        if let (Some(k), Some(InstData::Icmp { cc, args: [p, q] })) = (c.ic(on_eq), c.def(other)) {
            let (x, y, p, q) = (c.f.resolve(x), c.f.resolve(y), c.f.resolve(p), c.f.resolve(q));
            let when_equal = matches!(cc, IntCC::Eq | IntCC::Ule | IntCC::Uge | IntCC::Sle | IntCC::Sge);
            if ((x, y) == (p, q) || (x, y) == (q, p)) && k == when_equal as u128 {
                return Act::Replace(other);
            }
        }
    }
    match c.def(cond) {
        Some(InstData::Icmp { cc: cc @ (IntCC::Ne | IntCC::Eq), args: [x, y] }) if c.ic(y) == Some(0) => {
            let (p, q) = if cc == IntCC::Ne { (a, b) } else { (b, a) };
            return Act::Rewrite(InstData::Select { cond: x, args: [p, q] });
        }
        Some(InstData::Unary { op: UnaryOp::Uext, arg, .. }) => {
            return Act::Rewrite(InstData::Select { cond: arg, args: [a, b] });
        }
        _ => {}
    }
    // One bit kept in place: `(x >> k & 1) == 1 ? 1 << k : 0` is
    // `x & (1 << k)` (a flag copied from one word of bitfields to another).
    if ty.is_int()
        && c.ic(b) == Some(0)
        && let Some(m) = c.ic(a)
        && m.is_power_of_two()
        && let Some((x, k)) = tested_bit(c, cond)
        && c.ty(x) == ty
        && m == 1u128 << k
    {
        return Act::Rewrite(InstData::Binary { op: BinaryOp::Band, args: [x, a] });
    }
    if ty.is_int() && is_bool(c.f, cond) {
        match (c.ic(a), c.ic(b)) {
            (Some(1), Some(0)) => {
                if ty == Type::I8 {
                    return Act::Replace(cond);
                }
                return Act::Rewrite(InstData::Unary { op: UnaryOp::Uext, ty, arg: cond });
            }
            (Some(0), Some(1)) => {
                let Some(one) = c.konst(Type::I8, 1) else { return Act::Keep };
                let n = c.bin(BinaryOp::Bxor, cond, one);
                if ty == Type::I8 {
                    return Act::Replace(n);
                }
                return Act::Rewrite(InstData::Unary { op: UnaryOp::Uext, ty, arg: n });
            }
            _ => {}
        }
        // Counting: `c ? x + 1 : x` is `x + c` (and `c ? x : x + 1` is
        // `x + !c`) for a 0/1 condition.
        let plus_one = |c: &Cx, v: Value, x: Value| match c.def(v) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args: [p, q] }) => {
                (c.f.resolve(p) == x && c.ic(q) == Some(1)) || (c.f.resolve(q) == x && c.ic(p) == Some(1))
            }
            _ => false,
        };
        let (ra, rb) = (c.f.resolve(a), c.f.resolve(b));
        if ty != Type::I8 && plus_one(c, ra, rb) {
            let e = c.ins(InstData::Unary { op: UnaryOp::Uext, ty, arg: cond }, ty);
            return Act::Rewrite(InstData::Binary { op: BinaryOp::Iadd, args: [rb, e] });
        }
        if ty != Type::I8 && plus_one(c, rb, ra) {
            let Some(one) = c.konst(Type::I8, 1) else { return Act::Keep };
            let n = c.bin(BinaryOp::Bxor, cond, one);
            let e = c.ins(InstData::Unary { op: UnaryOp::Uext, ty, arg: n }, ty);
            return Act::Rewrite(InstData::Binary { op: BinaryOp::Iadd, args: [ra, e] });
        }
    }
    // Conditional accumulation: `c ? a + x : a` is `a + (c ? x : 0)`, so the
    // accumulator chain is one add (a reduction the unroller can split).
    if ty.is_int() && ty != Type::I128 {
        let (ra, rb) = (c.f.resolve(a), c.f.resolve(b));
        let other = |c: &Cx, v: Value, acc: Value| match c.def(v) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args: [p, q] }) => {
                if c.f.resolve(p) == acc {
                    Some(c.f.resolve(q))
                } else if c.f.resolve(q) == acc {
                    Some(c.f.resolve(p))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(x) = other(c, ra, rb)
            && let Some(z) = c.konst(ty, 0)
        {
            let s2 = c.ins(InstData::Select { cond, args: [x, z] }, ty);
            return Act::Rewrite(InstData::Binary { op: BinaryOp::Iadd, args: [rb, s2] });
        }
        if let Some(x) = other(c, rb, ra)
            && let Some(z) = c.konst(ty, 0)
        {
            let s2 = c.ins(InstData::Select { cond, args: [z, x] }, ty);
            return Act::Rewrite(InstData::Binary { op: BinaryOp::Iadd, args: [ra, s2] });
        }
    }
    Act::Keep
}

// ------------------------------------------------------------------ vectors

/// Same bits, possibly another type of the same width: `x` itself or a
/// `bitcast` (int <-> float lanes).
fn same_bits(c: &mut Cx, x: Value, ty: Type) -> Act {
    if c.ty(x) == ty {
        Act::Replace(x)
    } else {
        Act::Rewrite(InstData::Unary { op: UnaryOp::Bitcast, ty, arg: x })
    }
}

/// Byte range `[lo, hi)` of lane `lane` of `shape`.
fn lane_bytes(shape: VecShape, lane: u8) -> (u32, u32) {
    let w = shape.lane_bits() / 8;
    (lane as u32 * w, (lane as u32 + 1) * w)
}

/// The two 64-bit halves of `v` are known to be equal.
fn halves_equal(f: &Function, v: Value, depth: u32) -> bool {
    let v = f.resolve(v);
    let Some(d) = f.value_inst_data(v) else { return false };
    let rec = |x: Value| depth > 0 && halves_equal(f, x, depth - 1);
    match *d {
        InstData::Vconst { bits } => bits[0] == bits[1],
        InstData::Splat { .. } => true,
        InstData::VUnary { arg, .. } => rec(arg),
        InstData::VBinary { args: [a, b], .. }
        | InstData::VIcmp { args: [a, b], .. }
        | InstData::VFcmp { args: [a, b], .. } => rec(a) && rec(b),
        InstData::VSelect { args: [m, a, b] } => rec(m) && rec(a) && rec(b),
        // The high half selects the same source bytes as the low half.
        InstData::Shuffle { idx, .. } => (0..8).all(|i| idx[i] == idx[i + 8]),
        _ => false,
    }
}

/// Constant folding and identities of the vector instructions. Float lanes
/// only get bit-exact constant folding (as for scalars).
fn simplify_vector(c: &mut Cx, d: InstData) -> Act {
    use BinaryOp::*;
    match d {
        InstData::Splat { shape, arg } => {
            if let Some((_, x)) = const_of(c.f, arg) {
                return Act::Replace(c.vkonst(fold::vsplat(shape, x)));
            }
            // splat.64(extractlane.64(v, 0)) is v when v's halves are equal
            // (8-byte vectors are kept duplicated in a v128 between
            // lane-wise operations).
            if shape.lane_bits() == 64
                && let Some(InstData::ExtractLane { shape: s2, lane: 0, arg: v }) = c.def(arg)
                && s2.lane_bits() == 64
                && halves_equal(c.f, v, 6)
            {
                return Act::Replace(v);
            }
            Act::Keep
        }
        InstData::ExtractLane { shape, lane, arg } => {
            let ty = shape.lane_ty();
            if let Some(v) = c.vc(arg) {
                return c.konst(ty, fold::lane(shape, v, lane as u32)).map_or(Act::Keep, Act::Replace);
            }
            match c.def(arg) {
                // Every lane of a splat is its operand.
                Some(InstData::Splat { shape: s2, arg: x }) if s2.lane_bits() == shape.lane_bits() => same_bits(c, x, ty),
                Some(InstData::InsertLane { shape: s2, lane: l2, args: [v, x] }) => {
                    let (a0, a1) = lane_bytes(shape, lane);
                    let (b0, b1) = lane_bytes(s2, l2);
                    if (a0, a1) == (b0, b1) {
                        same_bits(c, x, ty)
                    } else if a1 <= b0 || b1 <= a0 {
                        // The inserted lane does not overlap the extracted one.
                        Act::Rewrite(InstData::ExtractLane { shape, lane, arg: v })
                    } else {
                        Act::Keep
                    }
                }
                Some(InstData::Shuffle { args, idx }) => {
                    // The lane's bytes come in order from one lane of one source.
                    let (a0, a1) = lane_bytes(shape, lane);
                    let k = idx[a0 as usize] as u32;
                    let w = a1 - a0;
                    let contiguous = (a0..a1).all(|i| idx[i as usize] as u32 == k + (i - a0));
                    if contiguous && k.is_multiple_of(w) && (k % 16) + w <= 16 {
                        let src = if k < 16 { args[0] } else { args[1] };
                        return Act::Rewrite(InstData::ExtractLane { shape, lane: ((k % 16) / w) as u8, arg: src });
                    }
                    Act::Keep
                }
                _ => Act::Keep,
            }
        }
        InstData::InsertLane { shape, lane, args: [v, x] } => {
            if let (Some(vb), Some((_, xb))) = (c.vc(v), const_of(c.f, x)) {
                return Act::Replace(c.vkonst(fold::set_lane(shape, vb, lane as u32, xb)));
            }
            // insertlane(v, extractlane(v, l), l) => v
            if let Some(InstData::ExtractLane { shape: s2, lane: l2, arg }) = c.def(x)
                && arg == v
                && l2 == lane
                && s2.lane_bits() == shape.lane_bits()
            {
                return Act::Replace(v);
            }
            // A later insert into the same lane overwrites an earlier one.
            if let Some(InstData::InsertLane { shape: s2, lane: l2, args: [v2, _] }) = c.def(v)
                && lane_bytes(s2, l2) == lane_bytes(shape, lane)
            {
                return Act::Rewrite(InstData::InsertLane { shape, lane, args: [v2, x] });
            }
            Act::Keep
        }
        InstData::VUnary { op, shape, arg } => {
            if let Some(x) = c.vc(arg)
                && let Some(r) = fold::vunary(op, shape, x)
            {
                return Act::Replace(c.vkonst(r));
            }
            match (op, c.def(arg)) {
                (UnaryOp::Ineg | UnaryOp::Bnot | UnaryOp::Fneg, Some(InstData::VUnary { op: op2, shape: s2, arg: y }))
                    if op2 == op && (op == UnaryOp::Bnot || s2 == shape) =>
                {
                    Act::Replace(y)
                }
                _ => Act::Keep,
            }
        }
        InstData::VBinary { op, shape, args: [a, b] } => {
            let (ca, cb) = (c.vc(a), c.vc(b));
            if let (Some(x), Some(y)) = (ca, cb) {
                if let Some(r) = fold::vbinary(op, shape, x, y) {
                    return Act::Replace(c.vkonst(r));
                }
                return Act::Keep;
            }
            if shape.is_float() {
                return Act::Keep;
            }
            if op.is_commutative() && ca.is_some() {
                return Act::Rewrite(InstData::VBinary { op, shape, args: [b, a] });
            }
            if a == b {
                match op {
                    Isub | Bxor => return Act::Replace(c.vkonst(0)),
                    Band | Bor | Smin | Smax | Umin | Umax => return Act::Replace(a),
                    _ => {}
                }
            }
            let Some(k) = cb.and_then(|v| fold::splat_value(shape, v)) else { return Act::Keep };
            let all = mask(shape.lane_ty(), u128::MAX);
            let lane_amt = k % shape.lane_bits() as u128;
            match op {
                Iadd | Isub | Bor | Bxor if k == 0 => Act::Replace(a),
                Ishl | Ushr | Sshr if lane_amt == 0 => Act::Replace(a),
                Imul if k == 1 => Act::Replace(a),
                Imul | Band if k == 0 => Act::Replace(b),
                Band if k == all => Act::Replace(a),
                Bor if k == all => Act::Replace(b),
                Bxor if k == all => Act::Rewrite(InstData::VUnary { op: UnaryOp::Bnot, shape, arg: a }),
                _ => Act::Keep,
            }
        }
        InstData::VIcmp { cc, shape, args: [a, b] } => {
            if let (Some(x), Some(y)) = (c.vc(a), c.vc(b)) {
                return Act::Replace(c.vkonst(fold::vicmp(cc, shape, x, y)));
            }
            if a == b {
                let t = matches!(cc, IntCC::Eq | IntCC::Ule | IntCC::Uge | IntCC::Sle | IntCC::Sge);
                return Act::Replace(c.vkonst(if t { u128::MAX } else { 0 }));
            }
            Act::Keep
        }
        InstData::VFcmp { cc, shape, args: [a, b] } => {
            if let (Some(x), Some(y)) = (c.vc(a), c.vc(b)) {
                return Act::Replace(c.vkonst(fold::vfcmp(cc, shape, x, y)));
            }
            Act::Keep
        }
        InstData::VSelect { args: [m, a, b] } => {
            if a == b {
                return Act::Replace(a);
            }
            match c.vc(m) {
                Some(u128::MAX) => Act::Replace(a),
                Some(0) => Act::Replace(b),
                Some(mb) => match (c.vc(a), c.vc(b)) {
                    (Some(x), Some(y)) => Act::Replace(c.vkonst(fold::vselect(mb, x, y))),
                    _ => Act::Keep,
                },
                None => Act::Keep,
            }
        }
        InstData::Shuffle { args: [a, b], idx } => {
            if let (Some(x), Some(y)) = (c.vc(a), c.vc(b)) {
                return Act::Replace(c.vkonst(fold::shuffle(x, y, &idx)));
            }
            if idx.iter().enumerate().all(|(i, &k)| k as usize == i) {
                return Act::Replace(a);
            }
            if idx.iter().enumerate().all(|(i, &k)| k as usize == i + 16) {
                return Act::Replace(b);
            }
            if a == b && idx.iter().any(|&k| k >= 16) {
                let mut n = idx;
                n.iter_mut().for_each(|k| *k &= 15);
                return Act::Rewrite(InstData::Shuffle { args: [a, b], idx: n });
            }
            if a != b && idx.iter().all(|&k| k < 16) {
                // Only the first operand is used.
                return Act::Rewrite(InstData::Shuffle { args: [a, a], idx });
            }
            if a != b && idx.iter().all(|&k| k >= 16) {
                let mut n = idx;
                n.iter_mut().for_each(|k| *k -= 16);
                return Act::Rewrite(InstData::Shuffle { args: [b, b], idx: n });
            }
            Act::Keep
        }
        InstData::VReduce { op, shape, arg } => {
            let ty = shape.lane_ty();
            if let Some(v) = c.vc(arg)
                && let Some(r) = fold::vreduce(op, shape, v) {
                    return c.konst(ty, r).map_or(Act::Keep, Act::Replace);
                }
            if let Some(InstData::Splat { shape: s2, arg: x }) = c.def(arg)
                && s2 == shape {
                    match op {
                        Smin | Smax | Umin | Umax => return Act::Replace(x),
                        Iadd => {
                            let n = c.konst(ty, shape.lanes() as u128);
                            return n.map_or(Act::Keep, |n| Act::Rewrite(InstData::Binary { op: Imul, args: [x, n] }));
                        }
                        _ => {}
                    }
                }
            Act::Keep
        }
        InstData::VBitmask { shape, arg } => {
            if let Some(v) = c.vc(arg) {
                let w = shape.lane_bits();
                let bits = (0..shape.lanes()).fold(0u128, |acc, i| acc | ((v >> (i * w + w - 1)) & 1) << i);
                return c.konst(Type::I32, bits).map_or(Act::Keep, Act::Replace);
            }
            // The sign bits of `x < 0` are those of `x` (`_mm_movemask_epi8`).
            if let Some(InstData::VIcmp { cc, shape: s2, args: [a, b] }) = c.def(arg)
                && s2.lane_bits() == shape.lane_bits()
                && let Some(x) = match cc {
                    IntCC::Slt if c.vc(b) == Some(0) => Some(a),
                    IntCC::Sgt if c.vc(a) == Some(0) => Some(b),
                    _ => None,
                }
            {
                return Act::Rewrite(InstData::VBitmask { shape, arg: x });
            }
            Act::Keep
        }
        _ => Act::Keep,
    }
}
