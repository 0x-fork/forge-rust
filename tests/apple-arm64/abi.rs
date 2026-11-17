#![no_std]

use core::sync::atomic::{AtomicU32, Ordering};

#[repr(C)]
pub struct Large(pub [u64; 3]);

#[repr(C)]
pub struct Pair(pub f64, pub f64);

unsafe extern "C" {
    fn c_variadic(tag: i32, ...) -> i32;
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_pair(pair: Pair) -> f64 {
    pair.0 + pair.1
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_large(a: u64, b: u64) -> Large {
    Large([a, b, a ^ b])
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_stack(_: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64, _: u64, a: u8, b: u8) -> u32 {
    a as u32 + b as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_variadic(x: i32) -> i32 {
    unsafe { c_variadic(1, x) }
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_atomic(p: &AtomicU32) -> u32 {
    p.fetch_add(1, Ordering::Relaxed)
}

core::arch::global_asm!(".globl _forge_asm", ".p2align 2", "_forge_asm:", "mov w0, #7", "ret");
