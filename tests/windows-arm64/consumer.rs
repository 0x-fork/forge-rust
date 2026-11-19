#![no_std]
#[link(name = "provider", kind = "dylib")]
unsafe extern "C" {
    #[link_name = "forge_shared"]
    static mut SHARED: [i32; 4];
    fn check_shared() -> i32;
}
#[unsafe(no_mangle)]
pub extern "system" fn mainCRTStartup() -> u32 {
    unsafe {
        if SHARED[3] != 17 {
            return 1;
        }
        SHARED[1] = SHARED[0] * 5;
        if check_shared() != 52 {
            return 2;
        }
    }
    0
}
