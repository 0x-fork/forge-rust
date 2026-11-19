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

// Only one FP register remains for Pair and one GPR remains for LargePair.
// Each aggregate must move to the stack intact in both call directions.
#[repr(C)]
pub struct LargePair(pub u64, pub u64);

unsafe extern "C" {
    fn c_spilled_pair(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, pair: Pair, tail: f64) -> f64;
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_spilled_pair(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, pair: LargePair, tail: u64) -> u64 {
    a + b + c + d + e + f + g + 2 * pair.0 + 3 * pair.1 + 7 * tail
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_calls_spilled_pair() -> f64 {
    unsafe { c_spilled_pair(1., 2., 3., 4., 5., 6., 7., Pair(8., 9.), 10.) }
}

// AAPCS64 passes homogeneous short-vector aggregates in SIMD registers.
// At v7 a two-member aggregate moves to the stack as a unit.
use core::arch::aarch64::{uint32x2_t, uint32x4_t};

#[repr(C)]
pub struct SmallVectors(pub uint32x2_t, pub uint32x2_t);

#[repr(C)]
pub struct LargeVectors(pub uint32x4_t, pub uint32x4_t);

#[unsafe(no_mangle)]
pub extern "C" fn forge_swap_large_vectors(pair: LargeVectors) -> LargeVectors {
    LargeVectors(pair.1, pair.0)
}

unsafe extern "C" {
    fn c_vector_sum(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, pair: SmallVectors, tail: u32) -> u32;
}

#[unsafe(no_mangle)]
pub extern "C" fn forge_calls_vector_sum() -> u32 {
    let vectors = unsafe { core::mem::transmute::<[[u32; 2]; 2], SmallVectors>([[2, 5], [7, 13]]) };
    unsafe { c_vector_sum(1., 2., 3., 4., 5., 6., 7., vectors, 29) }
}
