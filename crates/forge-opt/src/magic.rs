//! Magic numbers for division by constants (Granlund & Montgomery 1994;
//! Hacker's Delight ch. 10).

/// Unsigned division of a `n`-bit value known to be `< 2^input_bits` by `d`
/// (not a power of two, `1 < d < 2^n`, `n <= 64`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UMagic {
    /// `q = umulhi(x >> pre, m) >> post`
    Simple { pre: u32, m: u128, post: u32 },
    /// `t = umulhi(x, m); q = (((x - t) >> 1) + t) >> post`
    Add { m: u128, post: u32 },
}

fn ceil_log2(d: u128) -> u32 {
    128 - (d - 1).leading_zeros()
}

/// Finds `(m, s)` with `m < 2^n` such that `floor(x * m / 2^(n+s)) == x / d`
/// for all `x < 2^input_bits`.
fn find_simple(d: u128, n: u32, input_bits: u32) -> Option<(u128, u32)> {
    for s in 0..=n {
        let e_shift = n + s;
        if e_shift >= 127 {
            return None;
        }
        let p = 1u128 << e_shift;
        let m = p.div_ceil(d);
        if m >> n != 0 {
            continue;
        }
        let e = m * d - p;
        // Error bound: e * x < 2^(n+s) / d * ... => e <= 2^(n+s-input_bits)
        let bound_shift = (n + s).saturating_sub(input_bits);
        if e <= (1u128 << bound_shift) {
            return Some((m, s));
        }
    }
    None
}

pub fn unsigned(d: u64, n: u32, input_bits: u32) -> UMagic {
    let d = d as u128;
    debug_assert!(d > 1 && !d.is_power_of_two() && n <= 64);
    if let Some((m, s)) = find_simple(d, n, input_bits) {
        return UMagic::Simple { pre: 0, m, post: s };
    }
    let tz = d.trailing_zeros();
    if tz > 0 {
        if let Some((m, s)) = find_simple(d >> tz, n, input_bits.saturating_sub(tz)) {
            return UMagic::Simple { pre: tz, m, post: s };
        }
    }
    let l = ceil_log2(d);
    let m = (1u128 << (n + l)).div_ceil(d) - (1u128 << n);
    UMagic::Add { m, post: l - 1 }
}

/// Signed magic for `n`-bit division by `d` (`|d| >= 2`, not a power of two).
/// Returns `(m, s)` with `m` an `n`-bit pattern (sign matters).
/// `q = smulhi(x, m); if d > 0 && m < 0 { q += x }; if d < 0 && m > 0 { q -= x };
///  q >>= s (arith); q += q >>> (n-1)`.
pub fn signed(d: i64, n: u32) -> (u128, u32) {
    let maskn: u128 = if n == 128 { u128::MAX } else { (1u128 << n) - 1 };
    let two_n1: u128 = 1u128 << (n - 1);
    let ad: u128 = (d as i128).unsigned_abs();
    let t: u128 = two_n1 + if d < 0 { 1 } else { 0 };
    let anc = t - 1 - t % ad;
    let mut p = n - 1;
    let mut q1 = two_n1 / anc;
    let mut r1 = two_n1 - q1 * anc;
    let mut q2 = two_n1 / ad;
    let mut r2 = two_n1 - q2 * ad;
    loop {
        p += 1;
        q1 = (2 * q1) & maskn;
        r1 = (2 * r1) & maskn;
        if r1 >= anc {
            q1 = (q1 + 1) & maskn;
            r1 = (r1 - anc) & maskn;
        }
        q2 = (2 * q2) & maskn;
        r2 = (2 * r2) & maskn;
        if r2 >= ad {
            q2 = (q2 + 1) & maskn;
            r2 = (r2 - ad) & maskn;
        }
        let delta = ad - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let mut m = (q2 + 1) & maskn;
    if d < 0 {
        m = m.wrapping_neg() & maskn;
    }
    (m, p - n)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval_u(mg: UMagic, x: u128, n: u32) -> u128 {
        let mask = (1u128 << n) - 1;
        let mulhi = |a: u128, b: u128| (a * b) >> n; // n <= 32 in tests
        match mg {
            UMagic::Simple { pre, m, post } => mulhi(x >> pre, m) >> post,
            UMagic::Add { m, post } => {
                let t = mulhi(x, m);
                ((((x - t) & mask) >> 1) + t) >> post
            }
        }
    }

    fn sx(v: u128, n: u32) -> i128 {
        let s = 128 - n;
        ((v << s) as i128) >> s
    }

    fn eval_s(m: u128, s: u32, d: i64, x: i128, n: u32) -> i128 {
        let ms = sx(m, n);
        let mut q = (x * ms) >> n;
        if d > 0 && ms < 0 {
            q += x;
        }
        if d < 0 && ms > 0 {
            q -= x;
        }
        q >>= s;
        let qn = (q as u128) & ((1u128 << n) - 1);
        q + (qn >> (n - 1)) as i128
    }

    #[test]
    fn unsigned_exhaustive_8_and_16() {
        for n in [8u32, 16] {
            let lim = 1u64 << n;
            let step = if n == 8 { 1 } else { 97 };
            let mut d = 3u64;
            while d < lim {
                if !d.is_power_of_two() {
                    let mg = unsigned(d, n, n);
                    let xs: Vec<u128> = if n == 8 { (0..256).collect() } else { (0..lim as u128).step_by(13).chain([lim as u128 - 1]).collect() };
                    for x in xs {
                        assert_eq!(eval_u(mg, x, n), x / d as u128, "n={n} d={d} x={x} {mg:?}");
                    }
                }
                d += step;
            }
        }
    }

    #[test]
    fn unsigned_32_samples() {
        let n = 32;
        for d in [3u64, 5, 6, 7, 10, 12, 25, 100, 641, 1000, 7919, 0x7fff_ffff, 0x8000_0001, 0xffff_fffe, 0xffff_fffd] {
            let mg = unsigned(d, n, n);
            for x in [0u128, 1, 2, 3, 99, 1000, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0xffff_fffe, 123456789, 0xdead_beef] {
                assert_eq!(eval_u(mg, x, n), x / d as u128, "d={d} x={x} {mg:?}");
            }
        }
        // 7 needs the add form for full 32-bit inputs, but not for 8-bit inputs.
        assert!(matches!(unsigned(7, 32, 32), UMagic::Add { .. }));
        assert!(matches!(unsigned(7, 32, 8), UMagic::Simple { .. }));
    }

    #[test]
    fn signed_exhaustive_8() {
        let n = 8;
        for d in -128i64..128 {
            if d.unsigned_abs() < 2 || d.unsigned_abs().is_power_of_two() {
                continue;
            }
            let (m, s) = signed(d, n);
            for x in -128i128..128 {
                assert_eq!(eval_s(m, s, d, x, n), x / d as i128, "d={d} x={x} m={m:#x} s={s}");
            }
        }
    }

    #[test]
    fn signed_16_and_32_samples() {
        for n in [16u32, 32] {
            let half = 1i64 << (n - 1);
            for d in [3i64, -3, 5, 7, -7, 10, 100, -100, 641, 1000, 7919, half - 1, -(half - 1)] {
                let (m, s) = signed(d, n);
                for x in [0i128, 1, -1, 2, 99, -99, 1000, (half - 1) as i128, -(half as i128), -(half as i128) + 1, 12345, -54321] {
                    if x < -(half as i128) || x >= half as i128 {
                        continue;
                    }
                    assert_eq!(eval_s(m, s, d, x, n), x / d as i128, "n={n} d={d} x={x}");
                }
            }
        }
    }
}
