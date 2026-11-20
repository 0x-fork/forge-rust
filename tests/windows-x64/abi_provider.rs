#![feature(thread_local)]

#[thread_local]
pub static mut COUNTER: u64 = 7;

pub static mut WORDS: [u32; 3] = [5, 11, 19];

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Three(pub [u8; 3]);

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Large(pub [u64; 3]);

#[inline(never)]
pub extern "C" fn records(a: Three, value: Large, d: f64, extra: u64, tail: Three) -> Large {
    Large([value.0[0] + a.0[2] as u64, d as u64 + extra, value.0[2] + tail.0[1] as u64])
}

#[inline(never)]
pub extern "C" fn wide_c(x: u128, y: u128) -> u128 {
    x.rotate_left(33) ^ y
}

#[inline(never)]
pub fn wide_rust(a: u64, b: u64, c: u64, x: u128, tail: u64) -> u128 {
    (x + u128::from(a + b + c)).rotate_left(11) ^ u128::from(tail)
}

#[inline(never)]
pub fn pair(s: &str, n: usize) -> &str { &s[n..] }

#[inline(never)]
pub fn bump() -> u64 {
    unsafe { COUNTER += 1; COUNTER }
}
