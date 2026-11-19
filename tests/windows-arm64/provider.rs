#![no_std]
#[unsafe(no_mangle)]
pub static mut forge_shared: [i32; 4] = [7, 11, 13, 17];
#[unsafe(no_mangle)]
pub extern "C" fn check_shared() -> i32 {
    unsafe { forge_shared[1] + forge_shared[3] }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn check_variadic(x: f64, take: i32, mut args: ...) -> u64 {
    let extra = if take == 0 {
        0
    } else {
        unsafe { args.next_arg::<u32>() }
    };
    x.to_bits() ^ u64::from(extra)
}
