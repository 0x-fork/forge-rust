#[cfg(all(windows, target_arch = "x86_64", target_env = "gnu"))]
#[path = "build/windows_std.rs"]
mod windows_std;

fn main() {
    println!("cargo:rustc-check-cfg=cfg(forge_sectioned_std)");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=build/windows_std.rs");
    #[cfg(all(windows, target_arch = "x86_64", target_env = "gnu"))]
    if std::env::var("TARGET").as_deref() == Ok("x86_64-pc-windows-gnu") {
        match windows_std::prepare() {
            Ok(()) => println!("cargo:rustc-cfg=forge_sectioned_std"),
            Err(e) => println!("cargo:warning=using the original Windows standard library ({e})"),
        }
    }
}
