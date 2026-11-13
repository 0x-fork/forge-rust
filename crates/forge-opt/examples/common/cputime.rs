// Shared helper (included by examples): process user CPU time in seconds.
#[repr(C)]
struct Timeval {
    sec: i64,
    usec: i32,
    _pad: i32,
}
#[repr(C)]
struct Rusage {
    utime: Timeval,
    stime: Timeval,
    rest: [i64; 14],
}
unsafe extern "C" {
    fn getrusage(who: i32, usage: *mut Rusage) -> i32;
}
#[allow(dead_code)]
pub fn user_cpu() -> f64 {
    let mut r = Rusage { utime: Timeval { sec: 0, usec: 0, _pad: 0 }, stime: Timeval { sec: 0, usec: 0, _pad: 0 }, rest: [0; 14] };
    unsafe { getrusage(0, &mut r) };
    r.utime.sec as f64 + r.utime.usec as f64 * 1e-6 + r.stime.sec as f64 + r.stime.usec as f64 * 1e-6
}
