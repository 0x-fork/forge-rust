//! Exact semantics of the pure Forge IR operations on raw bit patterns.
//!
//! Every value is held as a `u128` bit pattern: integers are zero-extended
//! (masked to their width), `f32` uses the low 32 bits, `f64` the low 64.
//! This module is deliberately independent of `forge-opt`'s constant folder so
//! that differential tests compare two separate implementations.

use forge_ir::*;

use crate::Trap;

#[inline]
pub fn mask(ty: Type, bits: u128) -> u128 {
    let w = ty.bits();
    if w >= 128 { bits } else { bits & ((1u128 << w) - 1) }
}

/// Sign-extends the low `ty.bits()` bits to i128.
#[inline]
pub fn sext(ty: Type, bits: u128) -> i128 {
    let s = 128 - ty.bits();
    ((bits << s) as i128) >> s
}

#[inline]
fn f32_of(bits: u128) -> f32 {
    f32::from_bits(bits as u32)
}
#[inline]
fn f64_of(bits: u128) -> f64 {
    f64::from_bits(bits as u64)
}
#[inline]
fn of_f32(x: f32) -> u128 {
    x.to_bits() as u128
}
#[inline]
fn of_f64(x: f64) -> u128 {
    x.to_bits() as u128
}

fn signed_min(ty: Type) -> i128 {
    if ty.bits() >= 128 { i128::MIN } else { -(1i128 << (ty.bits() - 1)) }
}
fn signed_max(ty: Type) -> i128 {
    if ty.bits() >= 128 { i128::MAX } else { (1i128 << (ty.bits() - 1)) - 1 }
}

/// High 128 bits of the unsigned 256-bit product.
pub fn umulhi128(a: u128, b: u128) -> u128 {
    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64)
}

pub fn smulhi128(a: u128, b: u128) -> u128 {
    let mut hi = umulhi128(a, b);
    if (a as i128) < 0 {
        hi = hi.wrapping_sub(b);
    }
    if (b as i128) < 0 {
        hi = hi.wrapping_sub(a);
    }
    hi
}

pub fn unary(op: UnaryOp, from: Type, to: Type, x: u128) -> u128 {
    use UnaryOp::*;
    let w = from.bits();
    match op {
        Ineg => mask(to, 0u128.wrapping_sub(x)),
        Bnot => mask(to, !x),
        Clz => (mask(from, x).leading_zeros() - (128 - w)) as u128,
        Ctz => {
            let x = mask(from, x);
            if x == 0 { w as u128 } else { x.trailing_zeros() as u128 }
        }
        Popcnt => mask(from, x).count_ones() as u128,
        Bswap => mask(to, mask(from, x).swap_bytes() >> (128 - w)),
        Bitrev => mask(to, mask(from, x).reverse_bits() >> (128 - w)),
        Sext => mask(to, sext(from, x) as u128),
        Uext => mask(from, x),
        Trunc => mask(to, x),
        NonNull => mask(to, x),
        Fneg | Fabs | Sqrt | Floor | Ceil | FTrunc | Nearest | Round => {
            if from == Type::F32 {
                let a = f32_of(x);
                of_f32(match op {
                    Fneg => -a,
                    Fabs => a.abs(),
                    Sqrt => a.sqrt(),
                    Floor => a.floor(),
                    Ceil => a.ceil(),
                    FTrunc => a.trunc(),
                    Nearest => a.round_ties_even(),
                    _ => a.round(),
                })
            } else {
                let a = f64_of(x);
                of_f64(match op {
                    Fneg => -a,
                    Fabs => a.abs(),
                    Sqrt => a.sqrt(),
                    Floor => a.floor(),
                    Ceil => a.ceil(),
                    FTrunc => a.trunc(),
                    Nearest => a.round_ties_even(),
                    _ => a.round(),
                })
            }
        }
        SToF => {
            let v = sext(from, x);
            if to == Type::F32 { of_f32(v as f32) } else { of_f64(v as f64) }
        }
        UToF => {
            let v = mask(from, x);
            if to == Type::F32 { of_f32(v as f32) } else { of_f64(v as f64) }
        }
        FToSSat => {
            let f = if from == Type::F32 { f32_of(x) as f64 } else { f64_of(x) };
            // f32 -> f64 is exact, so converting through f64 gives the same result.
            let r: i128 = match to {
                Type::I8 => f as i8 as i128,
                Type::I16 => f as i16 as i128,
                Type::I32 => f as i32 as i128,
                Type::I64 => f as i64 as i128,
                _ => f as i128,
            };
            mask(to, r as u128)
        }
        FToUSat => {
            let f = if from == Type::F32 { f32_of(x) as f64 } else { f64_of(x) };
            let r: u128 = match to {
                Type::I8 => f as u8 as u128,
                Type::I16 => f as u16 as u128,
                Type::I32 => f as u32 as u128,
                Type::I64 => f as u64 as u128,
                _ => f as u128,
            };
            r
        }
        FPromote => of_f64(f32_of(x) as f64),
        FDemote => of_f32(f64_of(x) as f32),
        Bitcast => mask(to, x),
    }
}

pub fn binary(op: BinaryOp, ty: Type, a: u128, b: u128) -> Result<u128, Trap> {
    use BinaryOp::*;
    let w = ty.bits();
    let (a, b) = (mask(ty, a), mask(ty, b));
    let sa = || sext(ty, a);
    let sb = || sext(ty, b);
    Ok(match op {
        Iadd => mask(ty, a.wrapping_add(b)),
        Isub => mask(ty, a.wrapping_sub(b)),
        Imul => mask(ty, a.wrapping_mul(b)),
        Umulhi => {
            if w == 128 {
                umulhi128(a, b)
            } else {
                mask(ty, (a * b) >> w)
            }
        }
        Smulhi => {
            if w == 128 {
                smulhi128(a, b)
            } else {
                mask(ty, ((sa() * sb()) >> w) as u128)
            }
        }
        Udiv | Urem => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            if op == Udiv { a / b } else { a % b }
        }
        Sdiv | Srem => {
            if b == 0 {
                return Err(Trap::DivByZero);
            }
            if sa() == signed_min(ty) && sb() == -1 {
                return Err(Trap::IntOverflow);
            }
            mask(ty, if op == Sdiv { sa() / sb() } else { sa() % sb() } as u128)
        }
        Band => a & b,
        Bor => a | b,
        Bxor => a ^ b,
        Ishl => mask(ty, a << (b % w as u128)),
        Ushr => a >> (b % w as u128),
        Sshr => mask(ty, (sa() >> (b % w as u128)) as u128),
        Rotl | Rotr => {
            let mut amt = (b % w as u128) as u32;
            if op == Rotr {
                amt = (w - amt) % w;
            }
            if amt == 0 { a } else { mask(ty, (a << amt) | (a >> (w - amt))) }
        }
        Smin => {
            if sa() <= sb() {
                a
            } else {
                b
            }
        }
        Smax => {
            if sa() >= sb() {
                a
            } else {
                b
            }
        }
        Umin => a.min(b),
        Umax => a.max(b),
        Fadd | Fsub | Fmul | Fdiv | Fmin | Fmax | Fcopysign => {
            if ty == Type::F32 {
                let (x, y) = (f32_of(a), f32_of(b));
                of_f32(match op {
                    Fadd => x + y,
                    Fsub => x - y,
                    Fmul => x * y,
                    Fdiv => x / y,
                    Fmin => x.min(y),
                    Fmax => x.max(y),
                    _ => x.copysign(y),
                })
            } else {
                let (x, y) = (f64_of(a), f64_of(b));
                of_f64(match op {
                    Fadd => x + y,
                    Fsub => x - y,
                    Fmul => x * y,
                    Fdiv => x / y,
                    Fmin => x.min(y),
                    Fmax => x.max(y),
                    _ => x.copysign(y),
                })
            }
        }
    })
}

/// Returns `(value, overflow flag)`.
pub fn overflow(op: OverflowOp, ty: Type, a: u128, b: u128) -> (u128, bool) {
    use OverflowOp::*;
    let w = ty.bits();
    let (a, b) = (mask(ty, a), mask(ty, b));
    let (sa, sb) = (sext(ty, a), sext(ty, b));
    let in_srange = |v: i128| v >= signed_min(ty) && v <= signed_max(ty);
    match op {
        Uadd => {
            let (r, o) = a.overflowing_add(b);
            (mask(ty, r), o || (w < 128 && r > ty_mask(ty)))
        }
        Usub => (mask(ty, a.wrapping_sub(b)), a < b),
        Umul => {
            if w == 128 {
                let (r, o) = a.overflowing_mul(b);
                (r, o)
            } else if w == 64 {
                let r = a * b;
                (mask(ty, r), r > ty_mask(ty))
            } else {
                let r = a * b;
                (mask(ty, r), r > ty_mask(ty))
            }
        }
        Sadd => {
            if w == 128 {
                let (r, o) = (a as i128).overflowing_add(b as i128);
                (r as u128, o)
            } else {
                let r = sa + sb;
                (mask(ty, r as u128), !in_srange(r))
            }
        }
        Ssub => {
            if w == 128 {
                let (r, o) = (a as i128).overflowing_sub(b as i128);
                (r as u128, o)
            } else {
                let r = sa - sb;
                (mask(ty, r as u128), !in_srange(r))
            }
        }
        Smul => {
            if w == 128 {
                let (r, o) = (a as i128).overflowing_mul(b as i128);
                (r as u128, o)
            } else {
                let r = sa * sb;
                (mask(ty, r as u128), !in_srange(r))
            }
        }
    }
}

fn ty_mask(ty: Type) -> u128 {
    mask(ty, u128::MAX)
}

pub fn icmp(cc: IntCC, ty: Type, a: u128, b: u128) -> bool {
    let (a, b) = (mask(ty, a), mask(ty, b));
    let (sa, sb) = (sext(ty, a), sext(ty, b));
    match cc {
        IntCC::Eq => a == b,
        IntCC::Ne => a != b,
        IntCC::Slt => sa < sb,
        IntCC::Sle => sa <= sb,
        IntCC::Sgt => sa > sb,
        IntCC::Sge => sa >= sb,
        IntCC::Ult => a < b,
        IntCC::Ule => a <= b,
        IntCC::Ugt => a > b,
        IntCC::Uge => a >= b,
    }
}

pub fn fcmp(cc: FloatCC, ty: Type, a: u128, b: u128) -> bool {
    let (x, y) = if ty == Type::F32 { (f32_of(a) as f64, f32_of(b) as f64) } else { (f64_of(a), f64_of(b)) };
    match cc {
        FloatCC::Eq => x == y,
        FloatCC::Ne => x != y,
        FloatCC::Lt => x < y,
        FloatCC::Le => x <= y,
        FloatCC::Gt => x > y,
        FloatCC::Ge => x >= y,
        FloatCC::Ord => !x.is_nan() && !y.is_nan(),
        FloatCC::Uno => x.is_nan() || y.is_nan(),
    }
}

pub fn atomic_rmw(op: AtomicRmwOp, ty: Type, old: u128, v: u128) -> u128 {
    use AtomicRmwOp::*;
    let (o, v) = (mask(ty, old), mask(ty, v));
    mask(
        ty,
        match op {
            Xchg => v,
            Add => o.wrapping_add(v),
            Sub => o.wrapping_sub(v),
            And => o & v,
            Nand => !(o & v),
            Or => o | v,
            Xor => o ^ v,
            Smin => {
                if sext(ty, o) <= sext(ty, v) {
                    o
                } else {
                    v
                }
            }
            Smax => {
                if sext(ty, o) >= sext(ty, v) {
                    o
                } else {
                    v
                }
            }
            Umin => o.min(v),
            Umax => o.max(v),
        },
    )
}

/// Bits of an `iconst`/`fconst` instruction.
pub fn const_bits(d: &InstData) -> Option<u128> {
    match *d {
        InstData::Iconst { ty, imm } => Some(mask(ty, imm as i128 as u128)),
        InstData::Fconst { ty, bits } => Some(if ty == Type::F32 { bits as u32 as u128 } else { bits as u128 }),
        _ => None,
    }
}
