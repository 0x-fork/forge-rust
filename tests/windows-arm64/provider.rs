#![no_std]
#[unsafe(no_mangle)]
pub static mut forge_shared: [i32; 4] = [7, 11, 13, 17];
#[unsafe(no_mangle)]
pub extern "C" fn check_shared() -> i32 {
    unsafe { forge_shared[1] + forge_shared[3] }
}
