//! Constant folding of every pure operation, exactly per the IR semantics
//! (wrapping arithmetic, shift amounts modulo the width, saturating
//! float->int conversions, i8 0/1 flags). Values are bit patterns in `u128`
//! (integers zero-extended, floats as raw bits). Operations with undefined
//! behaviour (division by zero, `MIN / -1`) are not folded.

use forge_ir::*;

use crate::util::{mask, sext};

fn smin_of(ty: Type) -> i128 {
    if ty.bits() == 128 { i128::MIN } else { -(1i128 << (ty.bits() - 1)) }
}
fn smax_of(ty: Type) -> i128 {
    if ty.bits() == 128 { i128::MAX } else { (1i128 << (ty.bits() - 1)) - 1 }
}

fn f32b(b: u128) -> f32 {
    f32::from_bits(b as u32)
}
fn f64b(b: u128) -> f64 {
    f64::from_bits(b as u64)
}

fn mulhi_u128(a: u128, b: u128) -> u128 {
    let (al, ah) = (a & u64::MAX as u128, a >> 64);
    let (bl, bh) = (b & u64::MAX as u128, b >> 64);
    let ll = al * bl;
    let lh = al * bh;
    let hl = ah * bl;
    let hh = ah * bh;
    let carry = ((ll >> 64) + (lh & u64::MAX as u128) + (hl & u64::MAX as u128)) >> 64;
    hh + (lh >> 64) + (hl >> 64) + carry
}

pub fn unary(op: UnaryOp, from: Type, to: Type, x: u128) -> Option<u128> {
    use UnaryOp::*;
    let w = from.bits();
    let x = if from.is_int() { mask(from, x) } else { x };
    let fl = |r32: fn(f32) -> f32, r64: fn(f64) -> f64| -> u128 {
        if from == Type::F32 { r32(f32b(x)).to_bits() as u128 } else { r64(f64b(x)).to_bits() as u128 }
    };
    Some(match op {
        Ineg => mask(to, x.wrapping_neg()),
        Bnot => mask(to, !x),
        Clz => (x.leading_zeros() - (128 - w)) as u128,
        Ctz => {
            if x == 0 {
                w as u128
            } else {
                x.trailing_zeros() as u128
            }
        }
        Popcnt => x.count_ones() as u128,
        Bswap => x.swap_bytes() >> (128 - w),
        Bitrev => x.reverse_bits() >> (128 - w),
        Sext => mask(to, sext(from, x) as u128),
        Uext => x,
        Trunc => mask(to, x),
        NonNull => x,
        Fneg => fl(|a| -a, |a| -a),
        Fabs => fl(f32::abs, f64::abs),
        Sqrt => fl(f32::sqrt, f64::sqrt),
        Floor => fl(f32::floor, f64::floor),
        Ceil => fl(f32::ceil, f64::ceil),
        FTrunc => fl(f32::trunc, f64::trunc),
        Nearest => fl(f32::round_ties_even, f64::round_ties_even),
        Round => fl(f32::round, f64::round),
        SToF => {
            let s = sext(from, x);
            if to == Type::F32 { (s as f32).to_bits() as u128 } else { (s as f64).to_bits() as u128 }
        }
        UToF => {
            if to == Type::F32 {
                (x as f32).to_bits() as u128
            } else {
                (x as f64).to_bits() as u128
            }
        }
        FToSSat | FToUSat => {
            let v = if from == Type::F32 { f32b(x) as f64 } else { f64b(x) };
            let signed = op == FToSSat;
            match (to, signed) {
                (Type::I8, true) => v as i8 as u8 as u128,
                (Type::I16, true) => v as i16 as u16 as u128,
                (Type::I32, true) => v as i32 as u32 as u128,
                (Type::I64, true) => v as i64 as u64 as u128,
                (Type::I128, true) => v as i128 as u128,
                (Type::I8, false) => v as u8 as u128,
                (Type::I16, false) => v as u16 as u128,
                (Type::I32, false) => v as u32 as u128,
                (Type::I64, false) => v as u64 as u128,
                (_, false) => v as u128,
                _ => return None,
            }
        }
        FPromote => (f32b(x) as f64).to_bits() as u128,
        FDemote => (f64b(x) as f32).to_bits() as u128,
        Bitcast => {
            if to.is_float() {
                x
            } else {
                mask(to, x)
            }
        }
    })
}

/// Folds a binary op; `None` for undefined behaviour.
pub fn binary(op: BinaryOp, ty: Type, a: u128, b: u128) -> Option<u128> {
    use BinaryOp::*;
    let w = ty.bits();
    if op.is_float() {
        let r = if ty == Type::F32 {
            let (x, y) = (f32b(a), f32b(b));
            (match op {
                Fadd => x + y,
                Fsub => x - y,
                Fmul => x * y,
                Fdiv => x / y,
                Fmin => x.min(y),
                Fmax => x.max(y),
                _ => x.copysign(y),
            })
            .to_bits() as u128
        } else {
            let (x, y) = (f64b(a), f64b(b));
            (match op {
                Fadd => x + y,
                Fsub => x - y,
                Fmul => x * y,
                Fdiv => x / y,
                Fmin => x.min(y),
                Fmax => x.max(y),
                _ => x.copysign(y),
            })
            .to_bits() as u128
        };
        return Some(r);
    }
    let (a, b) = (mask(ty, a), mask(ty, b));
    let (sa, sb) = (sext(ty, a), sext(ty, b));
    let amt = (b % w as u128) as u32;
    Some(match op {
        Iadd => mask(ty, a.wrapping_add(b)),
        Isub => mask(ty, a.wrapping_sub(b)),
        Imul => mask(ty, a.wrapping_mul(b)),
        Umulhi => {
            if w == 128 {
                mulhi_u128(a, b)
            } else {
                mask(ty, a.wrapping_mul(b) >> w)
            }
        }
        Smulhi => {
            if w == 128 {
                let mut h = mulhi_u128(a, b);
                if sa < 0 {
                    h = h.wrapping_sub(b);
                }
                if sb < 0 {
                    h = h.wrapping_sub(a);
                }
                h
            } else {
                mask(ty, (sa.wrapping_mul(sb) >> w) as u128)
            }
        }
        Udiv => a.checked_div(b)?,
        Urem => a.checked_rem(b)?,
        Sdiv | Srem => {
            if b == 0 || (sa == smin_of(ty) && sb == -1) {
                return None;
            }
            mask(ty, if op == Sdiv { sa / sb } else { sa % sb } as u128)
        }
        Band => a & b,
        Bor => a | b,
        Bxor => a ^ b,
        Ishl => mask(ty, a << amt),
        Ushr => a >> amt,
        Sshr => mask(ty, (sa >> amt) as u128),
        Rotl => {
            if amt == 0 {
                a
            } else {
                mask(ty, (a << amt) | (a >> (w - amt)))
            }
        }
        Rotr => {
            if amt == 0 {
                a
            } else {
                mask(ty, (a >> amt) | (a << (w - amt)))
            }
        }
        Smin => {
            if sa < sb {
                a
            } else {
                b
            }
        }
        Smax => {
            if sa > sb {
                a
            } else {
                b
            }
        }
        Umin => a.min(b),
        Umax => a.max(b),
        _ => unreachable!(),
    })
}

/// `(value, overflowed)`.
pub fn overflow(op: OverflowOp, ty: Type, a: u128, b: u128) -> (u128, bool) {
    use OverflowOp::*;
    let w = ty.bits();
    let (a, b) = (mask(ty, a), mask(ty, b));
    let (sa, sb) = (sext(ty, a), sext(ty, b));
    let sfit = |v: i128| v < smin_of(ty) || v > smax_of(ty);
    if w == 128 {
        return match op {
            Uadd => a.overflowing_add(b),
            Usub => a.overflowing_sub(b),
            Umul => a.overflowing_mul(b),
            Sadd => {
                let (r, o) = sa.overflowing_add(sb);
                (r as u128, o)
            }
            Ssub => {
                let (r, o) = sa.overflowing_sub(sb);
                (r as u128, o)
            }
            Smul => {
                let (r, o) = sa.overflowing_mul(sb);
                (r as u128, o)
            }
        };
    }
    match op {
        Uadd => {
            let r = a + b;
            (mask(ty, r), r != mask(ty, r))
        }
        Usub => (mask(ty, a.wrapping_sub(b)), b > a),
        Umul => {
            let r = a * b; // a, b < 2^64
            (mask(ty, r), r != mask(ty, r))
        }
        Sadd => {
            let r = sa + sb;
            (mask(ty, r as u128), sfit(r))
        }
        Ssub => {
            let r = sa - sb;
            (mask(ty, r as u128), sfit(r))
        }
        Smul => {
            let r = sa * sb;
            (mask(ty, r as u128), sfit(r))
        }
    }
}

pub fn icmp(cc: IntCC, ty: Type, a: u128, b: u128) -> bool {
    let (a, b) = (mask(ty, a), mask(ty, b));
    let (sa, sb) = (sext(ty, a), sext(ty, b));
    match cc {
        IntCC::Eq => a == b,
        IntCC::Ne => a != b,
        IntCC::Ult => a < b,
        IntCC::Ule => a <= b,
        IntCC::Ugt => a > b,
        IntCC::Uge => a >= b,
        IntCC::Slt => sa < sb,
        IntCC::Sle => sa <= sb,
        IntCC::Sgt => sa > sb,
        IntCC::Sge => sa >= sb,
    }
}

pub fn fcmp(cc: FloatCC, ty: Type, a: u128, b: u128) -> bool {
    let (x, y) = if ty == Type::F32 { (f32b(a) as f64, f32b(b) as f64) } else { (f64b(a), f64b(b)) };
    match cc {
        FloatCC::Eq => x == y,
        FloatCC::Ne => x != y,
        FloatCC::Lt => x < y,
        FloatCC::Le => x <= y,
        FloatCC::Gt => x > y,
        FloatCC::Ge => x >= y,
        FloatCC::Ord => !(x.is_nan() || y.is_nan()),
        FloatCC::Uno => x.is_nan() || y.is_nan(),
    }
}

/// Minimum and maximum signed values of `ty` as bit patterns.
pub fn signed_min_bits(ty: Type) -> u128 {
    mask(ty, smin_of(ty) as u128)
}
pub fn signed_max_bits(ty: Type) -> u128 {
    mask(ty, smax_of(ty) as u128)
}
