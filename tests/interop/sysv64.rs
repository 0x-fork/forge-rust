#[repr(C)]
#[derive(Debug, PartialEq)]
pub struct Pair { sum: u64, mix: f64 }
unsafe extern "sysv64" {
    fn c_sysv(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, x: f64, y: f64) -> Pair;
    fn c_invoke_rust() -> Pair;
}
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "sysv64" fn rust_sysv(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, x: f64, y: f64) -> Pair {
    Pair { sum: a + b*2 + c*3 + d*4 + e*5 + f*6 + g*7 + h*8, mix: x * 2.0 + y }
}
fn main() {
    let p = unsafe { c_sysv(1,2,3,4,5,6,7,8,1.25,2.5) };
    assert_eq!(p, Pair { sum: 204, mix: 5.0 });
    let fp: unsafe extern "sysv64" fn(u64,u64,u64,u64,u64,u64,u64,u64,f64,f64)->Pair = std::hint::black_box(c_sysv);
    let q = unsafe { fp(8,7,6,5,4,3,2,1,2.5,1.25) };
    assert_eq!(q, Pair { sum: 120, mix: 6.25 });
    let r = unsafe { c_invoke_rust() };
    assert_eq!(r, p);
    println!("{p:?} {q:?} {r:?}");
}
