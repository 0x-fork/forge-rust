// CRC32 and crypto extension intrinsics of `core::arch::aarch64` (single
// instructions the backend emits for `__forge_a64_*` calls), plus two
// regressions found by building Forge with Forge. Output must match LLVM.

use std::hint::black_box;

#[cfg(target_arch = "aarch64")]
mod ext {
    use std::arch::aarch64::*;
    use std::hint::black_box;

    fn data(n: usize) -> Vec<u8> {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        (0..n)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                (x >> 24) as u8
            })
            .collect()
    }

    #[target_feature(enable = "crc")]
    unsafe fn crc(buf: &[u8]) -> [u32; 8] {
        let mut c = [!0u32; 8];
        for &b in buf {
            c[0] = __crc32b(c[0], b);
            c[4] = __crc32cb(c[4], b);
        }
        for h in buf.chunks_exact(2) {
            let v = u16::from_le_bytes([h[0], h[1]]);
            c[1] = __crc32h(c[1], v);
            c[5] = __crc32ch(c[5], v);
        }
        for w in buf.chunks_exact(4) {
            let v = u32::from_le_bytes(w.try_into().unwrap());
            c[2] = __crc32w(c[2], v);
            c[6] = __crc32cw(c[6], v);
        }
        for d in buf.chunks_exact(8) {
            let v = u64::from_le_bytes(d.try_into().unwrap());
            c[3] = __crc32d(c[3], v);
            c[7] = __crc32cd(c[7], v);
        }
        c
    }

    // A crc call in tail position must not become a branch.
    #[target_feature(enable = "crc")]
    #[inline(never)]
    unsafe fn crc_tail(c: u32, v: u64) -> u32 {
        __crc32d(c, v)
    }

    #[target_feature(enable = "sha2")]
    unsafe fn sha256_rounds(state: &mut [u32; 8], block: &[u8]) {
        unsafe {
            let mut abcd = vld1q_u32(state.as_ptr());
            let mut efgh = vld1q_u32(state.as_ptr().add(4));
            let mut m = [
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr()))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(16)))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(32)))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(block.as_ptr().add(48)))),
            ];
            for r in 0..16u32 {
                let k = vdupq_n_u32(0x428a_2f98u32.wrapping_mul(r + 1));
                let wk = vaddq_u32(m[(r % 4) as usize], k);
                let prev = abcd;
                abcd = vsha256hq_u32(abcd, efgh, wk);
                efgh = vsha256h2q_u32(efgh, prev, wk);
                let i = (r % 4) as usize;
                let s0 = vsha256su0q_u32(m[i], m[(i + 1) % 4]);
                m[i] = vsha256su1q_u32(s0, m[(i + 2) % 4], m[(i + 3) % 4]);
            }
            vst1q_u32(state.as_mut_ptr(), abcd);
            vst1q_u32(state.as_mut_ptr().add(4), efgh);
        }
    }

    #[target_feature(enable = "sha2")]
    unsafe fn sha1_rounds(state: &mut [u32; 5], block: &[u8]) {
        unsafe {
            let mut abcd = vld1q_u32(state.as_ptr());
            let mut e = state[4];
            let mut m = [
                vreinterpretq_u32_u8(vld1q_u8(block.as_ptr())),
                vreinterpretq_u32_u8(vld1q_u8(block.as_ptr().add(16))),
                vreinterpretq_u32_u8(vld1q_u8(block.as_ptr().add(32))),
                vreinterpretq_u32_u8(vld1q_u8(block.as_ptr().add(48))),
            ];
            for r in 0..12u32 {
                let i = (r % 4) as usize;
                let wk = vaddq_u32(m[i], vdupq_n_u32(0x5a82_7999 + r));
                let e1 = vsha1h_u32(vgetq_lane_u32::<0>(abcd));
                abcd = match r % 3 {
                    0 => vsha1cq_u32(abcd, e, wk),
                    1 => vsha1pq_u32(abcd, e, wk),
                    _ => vsha1mq_u32(abcd, e, wk),
                };
                e = e1;
                let s0 = vsha1su0q_u32(m[i], m[(i + 1) % 4], m[(i + 2) % 4]);
                m[i] = vsha1su1q_u32(s0, m[(i + 3) % 4]);
            }
            vst1q_u32(state.as_mut_ptr(), abcd);
            state[4] = e;
        }
    }

    #[target_feature(enable = "aes")]
    unsafe fn aes(block: &[u8], key: &[u8]) -> ([u8; 16], [u8; 16], u128) {
        unsafe {
            let mut x = vld1q_u8(block.as_ptr());
            let mut y = x;
            for r in 0..10 {
                let k = vld1q_u8(key.as_ptr().add(16 * (r % 3)));
                x = vaesmcq_u8(vaeseq_u8(x, k));
                y = vaesimcq_u8(vaesdq_u8(y, k));
            }
            let (mut a, mut b) = ([0u8; 16], [0u8; 16]);
            vst1q_u8(a.as_mut_ptr(), x);
            vst1q_u8(b.as_mut_ptr(), y);
            let p = u64::from_le_bytes(block[..8].try_into().unwrap());
            let q = u64::from_le_bytes(key[..8].try_into().unwrap());
            (a, b, vmull_p64(p, q))
        }
    }

    pub fn run() {
        if !(std::arch::is_aarch64_feature_detected!("crc")
            && std::arch::is_aarch64_feature_detected!("sha2")
            && std::arch::is_aarch64_feature_detected!("aes"))
        {
            println!("no crc/sha2/aes");
            return;
        }
        let buf = black_box(data(1 << 12));
        for n in [0, 1, 7, 8, 63, 64, 1000, 4096] {
            let c = unsafe { crc(&buf[..n]) };
            println!("crc {n}: {c:08x?}");
        }
        println!("crc tail: {:08x}", unsafe { crc_tail(black_box(0xdead_beef), black_box(0x0123_4567_89ab_cdef)) });
        let mut s = [0x6a09_e667u32, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19];
        for block in buf.chunks_exact(64).take(8) {
            unsafe { sha256_rounds(&mut s, block) };
        }
        println!("sha256 rounds: {s:08x?}");
        let mut s1 = [0x6745_2301u32, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0];
        for block in buf.chunks_exact(64).take(8) {
            unsafe { sha1_rounds(&mut s1, block) };
        }
        println!("sha1 rounds: {s1:08x?}");
        for i in 0..4 {
            let (a, b, p) = unsafe { aes(&buf[64 * i..], &buf[1024 + 48 * i..]) };
            println!("aes {i}: {a:02x?} {b:02x?} {p:032x}");
        }
    }
}

#[cfg(not(target_arch = "aarch64"))]
mod ext {
    pub fn run() {}
}

// `Option<&T>` is `noalias readonly` like `&T` but may be null: its loads
// must not be hoisted above the `Some` test.
#[inline(never)]
fn sum_with_optional(xs: &[u32], extra: Option<&(u64, u64)>) -> u64 {
    let mut s = 0u64;
    for &x in xs {
        if x & 1 == 1 {
            if let Some(e) = extra {
                s = s.wrapping_add(e.0 ^ e.1);
            }
        }
        s = s.wrapping_add(x as u64);
    }
    s
}

// Reversed iteration with a runtime trip count: the 4x unrolled copies must
// stop at the start of the slice for every length.
#[inline(never)]
fn extend_reversed(out: &mut Vec<[u64; 4]>, xs: &[[u64; 4]]) {
    out.extend(xs.iter().rev());
}

fn main() {
    ext::run();
    let xs: Vec<u32> = (0..100).collect();
    let e = (3u64, 5u64);
    println!("optional: {} {}", sum_with_optional(black_box(&xs), black_box(None)), sum_with_optional(black_box(&xs), black_box(Some(&e))));
    let items: Vec<[u64; 4]> = (0..40u64).map(|i| [i, i * i, i ^ 7, !i]).collect();
    for n in 0..items.len() {
        let mut out = Vec::new();
        extend_reversed(&mut out, black_box(&items[..n]));
        let h = out.iter().enumerate().fold(0u64, |h, (k, v)| h.wrapping_mul(31).wrapping_add(v[k % 4]));
        print!("{}:{h:x} ", out.len());
    }
    println!();
}
