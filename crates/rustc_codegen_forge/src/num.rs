//! Arithmetic, comparisons and numeric casts.

use forge_ir::{BinaryOp, FloatCC, IntCC, OverflowOp, Type, UnaryOp, Value};
use rustc_middle::mir::BinOp;
use rustc_middle::ty::layout::LayoutOf;
use rustc_middle::ty::{self, Ty};

use crate::base::{FunctionCx, type_sign};
use crate::place::{CValue, bug};

fn bin_op_to_intcc(op: BinOp, signed: bool) -> IntCC {
    match (op, signed) {
        (BinOp::Eq, _) => IntCC::Eq,
        (BinOp::Ne, _) => IntCC::Ne,
        (BinOp::Lt, true) => IntCC::Slt,
        (BinOp::Lt, false) => IntCC::Ult,
        (BinOp::Le, true) => IntCC::Sle,
        (BinOp::Le, false) => IntCC::Ule,
        (BinOp::Gt, true) => IntCC::Sgt,
        (BinOp::Gt, false) => IntCC::Ugt,
        (BinOp::Ge, true) => IntCC::Sge,
        (BinOp::Ge, false) => IntCC::Uge,
        _ => unreachable!(),
    }
}

pub(crate) fn codegen_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let lty = lhs.layout().ty;
    match bin_op {
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt
            if matches!(lty.kind(), ty::Bool | ty::Uint(_) | ty::Int(_) | ty::Char) =>
        {
            let signed = type_sign(lty);
            let a = lhs.load_scalar(fx);
            let b = rhs.load_scalar(fx);
            let v = fx.bcx.icmp(bin_op_to_intcc(bin_op, signed), a, b);
            return CValue::by_val(v, fx.layout_of(fx.tcx.types.bool));
        }
        BinOp::Cmp if matches!(lty.kind(), ty::Bool | ty::Uint(_) | ty::Int(_) | ty::Char) => {
            let signed = type_sign(lty);
            let a = lhs.load_scalar(fx);
            let b = rhs.load_scalar(fx);
            let gt = fx.bcx.icmp(bin_op_to_intcc(BinOp::Gt, signed), a, b);
            let lt = fx.bcx.icmp(bin_op_to_intcc(BinOp::Lt, signed), a, b);
            let v = fx.bcx.isub(gt, lt);
            return CValue::by_val(v, fx.layout_of(fx.tcx.ty_ordering_enum(fx.mir.span)));
        }
        _ => {}
    }
    match lty.kind() {
        ty::Bool => {
            let a = lhs.load_scalar(fx);
            let b = rhs.load_scalar(fx);
            let v = match bin_op {
                BinOp::BitXor => fx.bcx.bxor(a, b),
                BinOp::BitAnd => fx.bcx.band(a, b),
                BinOp::BitOr => fx.bcx.bor(a, b),
                _ => bug(format_args!("{bin_op:?} on bool")),
            };
            CValue::by_val(v, fx.layout_of(fx.tcx.types.bool))
        }
        ty::Uint(_) | ty::Int(_) => codegen_int_binop(fx, bin_op, lhs, rhs),
        ty::Float(_) => codegen_float_binop(fx, bin_op, lhs, rhs),
        ty::RawPtr(..) | ty::FnPtr(..) => codegen_ptr_binop(fx, bin_op, lhs, rhs),
        _ => bug(format_args!("{bin_op:?} on {lty:?}")),
    }
}

pub(crate) fn codegen_int_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let signed = type_sign(lhs.layout().ty);
    let a = lhs.load_scalar(fx);
    let b = rhs.load_scalar(fx);
    let ty = fx.bcx.ty(a);
    let op = match bin_op {
        BinOp::Add | BinOp::AddUnchecked => BinaryOp::Iadd,
        BinOp::Sub | BinOp::SubUnchecked => BinaryOp::Isub,
        BinOp::Mul | BinOp::MulUnchecked => BinaryOp::Imul,
        BinOp::Div => {
            if signed {
                BinaryOp::Sdiv
            } else {
                BinaryOp::Udiv
            }
        }
        BinOp::Rem => {
            if signed {
                BinaryOp::Srem
            } else {
                BinaryOp::Urem
            }
        }
        BinOp::BitXor => BinaryOp::Bxor,
        BinOp::BitAnd => BinaryOp::Band,
        BinOp::BitOr => BinaryOp::Bor,
        BinOp::Shl | BinOp::ShlUnchecked => BinaryOp::Ishl,
        BinOp::Shr | BinOp::ShrUnchecked => {
            if signed {
                BinaryOp::Sshr
            } else {
                BinaryOp::Ushr
            }
        }
        _ => bug(format_args!("int binop {bin_op:?}")),
    };
    let b = if matches!(op, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr) { fx.bcx.int_cast(b, ty, false) } else { b };
    if fx.tcx.sess.target.llvm_target != "x86_64-pc-windows-gnu" && ty == Type::I128 && matches!(op, BinaryOp::Sdiv | BinaryOp::Udiv | BinaryOp::Srem | BinaryOp::Urem) {
        let name = match op {
            BinaryOp::Sdiv => "__divti3",
            BinaryOp::Udiv => "__udivti3",
            BinaryOp::Srem => "__modti3",
            _ => "__umodti3",
        };
        let v = fx.lib_call(name, &[Type::I128, Type::I128], &[Type::I128], &[a, b])[0];
        return CValue::by_val(v, lhs.layout());
    }
    let mut v = fx.bcx.binary(op, a, b);
    if bin_op == BinOp::MulUnchecked && ty != Type::I128 && fx.emit_nonnull {
        // The product does not wrap: it is zero only if a factor is.
        // `cap * size_of::<T>()` of a `Vec` whose `cap` was just tested
        // is not tested again before the buffer is freed.
        let za = fx.bcx.icmp_imm(IntCC::Eq, a, 0);
        let zb = fx.bcx.icmp_imm(IntCC::Eq, b, 0);
        let z = fx.bcx.bor(za, zb);
        let zero = fx.bcx.iconst(ty, 0);
        let nz = fx.bcx.unary(UnaryOp::NonNull, ty, v);
        v = fx.bcx.select(z, zero, nz);
    }
    CValue::by_val(v, lhs.layout())
}

pub(crate) fn codegen_checked_int_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let signed = type_sign(lhs.layout().ty);
    let a = lhs.load_scalar(fx);
    let b = rhs.load_scalar(fx);
    let op = match (bin_op, signed) {
        (BinOp::Add, false) => OverflowOp::Uadd,
        (BinOp::Add, true) => OverflowOp::Sadd,
        (BinOp::Sub, false) => OverflowOp::Usub,
        (BinOp::Sub, true) => OverflowOp::Ssub,
        (BinOp::Mul, false) => OverflowOp::Umul,
        (BinOp::Mul, true) => OverflowOp::Smul,
        _ => bug(format_args!("checked {bin_op:?}")),
    };
    let (v, of) = fx.bcx.overflow(op, a, b);
    let out = fx.layout_of(Ty::new_tup(fx.tcx, &[lhs.layout().ty, fx.tcx.types.bool]));
    CValue::by_val_pair(v, of, out)
}

pub(crate) fn codegen_saturating_int_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let signed = type_sign(lhs.layout().ty);
    let checked = codegen_checked_int_binop(fx, bin_op, lhs, rhs);
    let (val, of) = checked.load_scalar_pair(fx);
    let ty = fx.bcx.ty(val);
    let (min, max) = int_min_max(fx, ty, signed);
    let v = match (bin_op, signed) {
        (BinOp::Add, false) => fx.bcx.select(of, max, val),
        (BinOp::Sub, false) => fx.bcx.select(of, min, val),
        (BinOp::Add, true) => {
            let r = rhs.load_scalar(fx);
            let z = fx.bcx.iconst(ty, 0);
            let ge = fx.bcx.icmp(IntCC::Sge, r, z);
            let sat = fx.bcx.select(ge, max, min);
            fx.bcx.select(of, sat, val)
        }
        (BinOp::Sub, true) => {
            let r = rhs.load_scalar(fx);
            let z = fx.bcx.iconst(ty, 0);
            let ge = fx.bcx.icmp(IntCC::Sge, r, z);
            let sat = fx.bcx.select(ge, min, max);
            fx.bcx.select(of, sat, val)
        }
        _ => unreachable!(),
    };
    CValue::by_val(v, lhs.layout())
}

fn int_min_max(fx: &mut FunctionCx<'_, '_, '_>, ty: Type, signed: bool) -> (Value, Value) {
    let bits = ty.bits();
    let (min, max): (u128, u128) = if signed {
        let min = 1u128 << (bits - 1);
        (min, min - 1)
    } else {
        (0, if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 })
    };
    (fx.iconst_bits(ty, min), fx.iconst_bits(ty, max))
}

pub(crate) fn codegen_float_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let a = lhs.load_scalar(fx);
    let b = rhs.load_scalar(fx);
    let ty = fx.bcx.ty(a);
    let v = match bin_op {
        BinOp::Add => fx.bcx.binary(BinaryOp::Fadd, a, b),
        BinOp::Sub => fx.bcx.binary(BinaryOp::Fsub, a, b),
        BinOp::Mul => fx.bcx.binary(BinaryOp::Fmul, a, b),
        BinOp::Div => fx.bcx.binary(BinaryOp::Fdiv, a, b),
        BinOp::Rem => {
            let name = if ty == Type::F32 { "fmodf" } else { "fmod" };
            fx.lib_call(name, &[ty, ty], &[ty], &[a, b])[0]
        }
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt => {
            let cc = match bin_op {
                BinOp::Eq => FloatCC::Eq,
                BinOp::Lt => FloatCC::Lt,
                BinOp::Le => FloatCC::Le,
                BinOp::Ne => FloatCC::Ne,
                BinOp::Ge => FloatCC::Ge,
                _ => FloatCC::Gt,
            };
            let v = fx.bcx.fcmp(cc, a, b);
            return CValue::by_val(v, fx.layout_of(fx.tcx.types.bool));
        }
        _ => bug(format_args!("float binop {bin_op:?}")),
    };
    CValue::by_val(v, lhs.layout())
}

fn codegen_ptr_binop<'tcx>(
    fx: &mut FunctionCx<'_, '_, 'tcx>,
    bin_op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
) -> CValue<'tcx> {
    let is_thin = lhs.layout().ty.builtin_deref(true).map(|t| !fx.type_has_metadata(t)).unwrap_or(true);
    let bool_layout = fx.layout_of(fx.tcx.types.bool);
    if is_thin {
        match bin_op {
            BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt => {
                let a = lhs.load_scalar(fx);
                let b = rhs.load_scalar(fx);
                let v = fx.bcx.icmp(bin_op_to_intcc(bin_op, false), a, b);
                CValue::by_val(v, bool_layout)
            }
            BinOp::Offset => {
                let pointee = lhs.layout().ty.builtin_deref(true).unwrap();
                let size = fx.layout_of(pointee).size.bytes() as i64;
                let off = rhs.load_scalar(fx);
                let diff = fx.bcx.imul_imm(off, size);
                let base = lhs.load_scalar(fx);
                CValue::by_val(fx.bcx.iadd(base, diff), lhs.layout())
            }
            _ => bug(format_args!("{bin_op:?} on thin pointer")),
        }
    } else {
        let (lp, le) = lhs.load_scalar_pair(fx);
        let (rp, re) = rhs.load_scalar_pair(fx);
        let v = match bin_op {
            BinOp::Eq => {
                let a = fx.bcx.icmp(IntCC::Eq, lp, rp);
                let b = fx.bcx.icmp(IntCC::Eq, le, re);
                fx.bcx.band(a, b)
            }
            BinOp::Ne => {
                let a = fx.bcx.icmp(IntCC::Ne, lp, rp);
                let b = fx.bcx.icmp(IntCC::Ne, le, re);
                fx.bcx.bor(a, b)
            }
            BinOp::Lt | BinOp::Le | BinOp::Ge | BinOp::Gt => {
                let eq = fx.bcx.icmp(IntCC::Eq, lp, rp);
                let cc = bin_op_to_intcc(bin_op, false);
                let pc = fx.bcx.icmp(cc, lp, rp);
                let ec = fx.bcx.icmp(cc, le, re);
                fx.bcx.select(eq, ec, pc)
            }
            _ => bug(format_args!("{bin_op:?} on wide pointer")),
        };
        CValue::by_val(v, bool_layout)
    }
}

/// Rust `as` between scalar int/float types.
pub(crate) fn int_or_float_cast(
    fx: &mut FunctionCx<'_, '_, '_>,
    from: Value,
    from_signed: bool,
    to: Type,
    to_signed: bool,
) -> Value {
    let from_ty = fx.bcx.ty(from);
    match (from_ty.is_int(), to.is_int()) {
        (true, true) => fx.bcx.int_cast(from, to, from_signed),
        (false, false) => match from_ty.bits().cmp(&to.bits()) {
            std::cmp::Ordering::Less => fx.bcx.unary(UnaryOp::FPromote, to, from),
            std::cmp::Ordering::Greater => fx.bcx.unary(UnaryOp::FDemote, to, from),
            std::cmp::Ordering::Equal => from,
        },
        (true, false) => {
            if from_ty == Type::I128 && fx.tcx.sess.target.llvm_target != "x86_64-pc-windows-gnu" {
                let name = match (from_signed, to) {
                    (true, Type::F32) => "__floattisf",
                    (true, _) => "__floattidf",
                    (false, Type::F32) => "__floatuntisf",
                    (false, _) => "__floatuntidf",
                };
                return fx.lib_call(name, &[Type::I128], &[to], &[from])[0];
            }
            let op = if from_signed { UnaryOp::SToF } else { UnaryOp::UToF };
            fx.bcx.unary(op, to, from)
        }
        (false, true) => {
            if to == Type::I128 {
                return float_to_i128_sat(fx, from, to_signed);
            }
            if to.bits() < 32 {
                // Saturate through i32, then clamp to the narrow range.
                let op = if to_signed { UnaryOp::FToSSat } else { UnaryOp::FToUSat };
                let wide = fx.bcx.unary(op, Type::I32, from);
                let (lo, hi): (i64, i64) = if to_signed {
                    (-(1i64 << (to.bits() - 1)), (1i64 << (to.bits() - 1)) - 1)
                } else {
                    (0, (1i64 << to.bits()) - 1)
                };
                let clamped = if to_signed {
                    let lo = fx.bcx.iconst(Type::I32, lo);
                    let hi = fx.bcx.iconst(Type::I32, hi);
                    let t = fx.bcx.binary(BinaryOp::Smax, wide, lo);
                    fx.bcx.binary(BinaryOp::Smin, t, hi)
                } else {
                    let hi = fx.bcx.iconst(Type::I32, hi);
                    fx.bcx.binary(BinaryOp::Umin, wide, hi)
                };
                fx.bcx.unary(UnaryOp::Trunc, to, clamped)
            } else {
                let op = if to_signed { UnaryOp::FToSSat } else { UnaryOp::FToUSat };
                fx.bcx.unary(op, to, from)
            }
        }
    }
}

/// Saturating float -> i128/u128 conversion via compiler-builtins.
fn float_to_i128_sat(fx: &mut FunctionCx<'_, '_, '_>, from: Value, signed: bool) -> Value {
    let fty = fx.bcx.ty(from);
    let name = match (signed, fty) {
        (true, Type::F32) => "__fixsfti",
        (true, _) => "__fixdfti",
        (false, Type::F32) => "__fixunssfti",
        (false, _) => "__fixunsdfti",
    };
    let raw = if fx.tcx.sess.target.llvm_target == "x86_64-pc-windows-gnu" {
        fx.bcx.unary(if signed { UnaryOp::FToSSat } else { UnaryOp::FToUSat }, Type::I128, from)
    } else {
        fx.lib_call(name, &[fty], &[Type::I128], &[from])[0]
    };
    // Clamp out-of-range and NaN explicitly (builtins are not saturating).
    let (min_f, max_f, min_i, max_i): (f64, f64, u128, u128) = if signed {
        (-(2f64.powi(127)), 2f64.powi(127), 1u128 << 127, (1u128 << 127) - 1)
    } else {
        (0.0, 2f64.powi(128), 0, u128::MAX)
    };
    let lo = if fty == Type::F32 { fx.bcx.f32const(min_f as f32) } else { fx.bcx.f64const(min_f) };
    let hi = if fty == Type::F32 { fx.bcx.f32const(max_f as f32) } else { fx.bcx.f64const(max_f) };
    let below = fx.bcx.fcmp(FloatCC::Lt, from, lo);
    let above = fx.bcx.fcmp(FloatCC::Ge, from, hi);
    let nan = fx.bcx.fcmp(FloatCC::Uno, from, from);
    let min_v = fx.iconst_bits(Type::I128, min_i);
    let max_v = fx.iconst_bits(Type::I128, max_i);
    let zero = fx.bcx.iconst(Type::I128, 0);
    let v = fx.bcx.select(below, min_v, raw);
    let v = fx.bcx.select(above, max_v, v);
    fx.bcx.select(nan, zero, v)
}
