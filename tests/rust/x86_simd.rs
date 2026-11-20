// SSE2 as hashbrown and memchr use it: unaligned loads, byte compares and
// `movemask` (`simd_bitmask`) of every lane width. Prints the same on every
// target through a scalar model, so the output is also checked against it.

#[cfg(target_arch = "x86_64")]
mod sse2 {
    use std::arch::x86_64::*;

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn check_clmul() {
        let (a, b) = std::hint::black_box(([3u64, 0x8000_0000_0000_0001], [7u64, u64::MAX]));
        let (x, y) = unsafe { (_mm_loadu_si128(a.as_ptr().cast()), _mm_loadu_si128(b.as_ptr().cast())) };
        let products = [_mm_clmulepi64_si128::<0>(x, y), _mm_clmulepi64_si128::<1>(x, y),
                        _mm_clmulepi64_si128::<16>(x, y), _mm_clmulepi64_si128::<17>(x, y)];
        for (i, product) in products.into_iter().enumerate() {
            let mut expected = 0u128;
            for k in 0..64 {
                if (b[i / 2] >> k) & 1 != 0 { expected ^= u128::from(a[i % 2]) << k; }
            }
            assert_eq!(unsafe { std::mem::transmute::<__m128i, u128>(product) }, expected);
        }
    }

    pub fn eq_mask(hay: &[u8], needle: u8) -> u32 {
        assert!(hay.len() >= 16);
        unsafe {
            let v = _mm_loadu_si128(hay.as_ptr() as *const __m128i);
            _mm_movemask_epi8(_mm_cmpeq_epi8(v, _mm_set1_epi8(needle as i8))) as u32
        }
    }
    pub fn sign_mask8(b: &[u8; 16]) -> u32 {
        unsafe { _mm_movemask_epi8(_mm_loadu_si128(b.as_ptr() as *const __m128i)) as u32 }
    }
    pub fn sign_mask16(b: &[u8; 16]) -> u32 {
        // The high byte of every 16-bit lane, after an arithmetic shift.
        let m = unsafe { _mm_movemask_epi8(_mm_srai_epi16(_mm_loadu_si128(b.as_ptr() as *const __m128i), 15)) as u32 };
        (0..8).fold(0, |acc, i| acc | ((m >> (2 * i)) & 1) << i)
    }
    pub fn sign_mask32(b: &[u8; 16]) -> u32 {
        unsafe { _mm_movemask_ps(_mm_castsi128_ps(_mm_loadu_si128(b.as_ptr() as *const __m128i))) as u32 }
    }
    pub fn sign_mask64(b: &[u8; 16]) -> u32 {
        unsafe { _mm_movemask_pd(_mm_castsi128_pd(_mm_loadu_si128(b.as_ptr() as *const __m128i))) as u32 }
    }
    /// Index of the first byte with the high bit clear (a full hashbrown group scan).
    pub fn first_full(ctrl: &[u8]) -> Option<usize> {
        for (k, g) in ctrl.chunks_exact(16).enumerate() {
            let m = unsafe { _mm_movemask_epi8(_mm_loadu_si128(g.as_ptr() as *const __m128i)) as u16 };
            if m != 0xffff {
                return Some(k * 16 + (!m).trailing_zeros() as usize);
            }
        }
        None
    }
}

mod model {
    fn signs(b: &[u8], width: usize) -> u32 {
        b.chunks_exact(width).enumerate().fold(0, |acc, (i, l)| acc | ((l[width - 1] >> 7) as u32) << i)
    }
    pub fn eq_mask(hay: &[u8], needle: u8) -> u32 {
        hay[..16].iter().enumerate().fold(0, |acc, (i, &b)| acc | ((b == needle) as u32) << i)
    }
    pub fn sign_mask8(b: &[u8; 16]) -> u32 {
        signs(b, 1)
    }
    pub fn sign_mask16(b: &[u8; 16]) -> u32 {
        signs(b, 2)
    }
    pub fn sign_mask32(b: &[u8; 16]) -> u32 {
        signs(b, 4)
    }
    pub fn sign_mask64(b: &[u8; 16]) -> u32 {
        signs(b, 8)
    }
    pub fn first_full(ctrl: &[u8]) -> Option<usize> {
        ctrl[..ctrl.len() / 16 * 16].iter().position(|&b| b & 0x80 == 0)
    }
}

#[cfg(not(target_arch = "x86_64"))]
use model as sse2;

fn main() {
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("pclmulqdq") { unsafe { sse2::check_clmul() } }

    let mut x = 0x9e3779b97f4a7c15u64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let mut sum = [0u64; 6];
    for round in 0..2000 {
        let mut b = [0u8; 16];
        for (i, v) in b.iter_mut().enumerate() {
            *v = (next() >> (i % 7)) as u8;
            if round % 5 == 0 {
                *v &= 0x83;
            }
        }
        let hay: Vec<u8> = std::hint::black_box(b.to_vec());
        let needle = b[(round % 16) as usize];
        let got = [
            sse2::eq_mask(&hay, needle),
            sse2::sign_mask8(&b),
            sse2::sign_mask16(&b),
            sse2::sign_mask32(&b),
            sse2::sign_mask64(&b),
        ];
        let want = [
            model::eq_mask(&hay, needle),
            model::sign_mask8(&b),
            model::sign_mask16(&b),
            model::sign_mask32(&b),
            model::sign_mask64(&b),
        ];
        assert_eq!(got, want, "round {round}: {b:02x?}");
        for (s, g) in sum.iter_mut().zip(got) {
            *s = s.wrapping_mul(31).wrapping_add(g as u64);
        }
        let mut ctrl = vec![0xffu8; 64];
        let at = (next() % 80) as usize;
        if at < 64 {
            ctrl[at] = (next() & 0x7f) as u8;
        }
        let ctrl = std::hint::black_box(ctrl);
        assert_eq!(sse2::first_full(&ctrl), model::first_full(&ctrl));
        sum[5] = sum[5].wrapping_mul(31).wrapping_add(sse2::first_full(&ctrl).map_or(99, |i| i as u64));
    }
    println!("masks {sum:x?}");

    // The same probing through std's hash map (SwissTable groups).
    let mut m = std::collections::HashMap::new();
    for i in 0..20000u64 {
        *m.entry(i.wrapping_mul(0x9e3779b97f4a7c15) % 5003).or_insert(0u64) += i;
    }
    let mut acc = 0u64;
    for k in 0..6000u64 {
        if let Some(v) = m.get(&k) {
            acc = acc.wrapping_add(*v ^ k);
        }
    }
    m.retain(|k, _| k % 3 != 0);
    println!("map {} {} {}", m.len(), acc, m.values().fold(0u64, |a, v| a.wrapping_add(*v)));
}
