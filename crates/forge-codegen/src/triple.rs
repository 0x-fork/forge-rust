//! Target triples (`aarch64-apple-darwin`, `arm64-apple-macosx11.0.0`, ...).

use std::fmt;

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum Arch {
    Aarch64,
    X86_64,
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum OperatingSystem {
    /// macOS / iOS / any Darwin flavour.
    Darwin,
    Linux,
    Windows,
    Unknown,
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum BinaryFormat {
    MachO,
    Elf,
    Coff,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Triple {
    pub arch: Arch,
    pub os: OperatingSystem,
    pub format: BinaryFormat,
    /// Minimum OS version from the triple (e.g. `macosx11.0.0` -> (11, 0, 0)).
    pub os_version: Option<(u16, u8, u8)>,
    /// The string this triple was parsed from.
    pub text: String,
}

impl Triple {
    pub fn parse(s: &str) -> Result<Triple, String> {
        let mut parts = s.split('-');
        let arch_s = parts.next().unwrap_or("");
        let arch = match arch_s {
            "aarch64" | "arm64" | "arm64e" => Arch::Aarch64,
            "x86_64" | "amd64" => Arch::X86_64,
            _ => return Err(format!("unsupported architecture `{arch_s}` in triple `{s}`")),
        };
        let rest: Vec<&str> = parts.collect();
        let mut os = OperatingSystem::Unknown;
        let mut os_version = None;
        for p in &rest {
            let name: String = p.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
            let ver = &p[name.len()..];
            let this = match name.as_str() {
                "darwin" | "macosx" | "macos" | "ios" | "tvos" | "watchos" | "visionos" => OperatingSystem::Darwin,
                "linux" => OperatingSystem::Linux,
                "windows" | "win32" => OperatingSystem::Windows,
                _ => continue,
            };
            os = this;
            if !ver.is_empty() && name != "darwin" {
                let mut it = ver.split('.').map(|x| x.parse::<u32>().unwrap_or(0));
                let a = it.next().unwrap_or(0);
                let b = it.next().unwrap_or(0);
                let c = it.next().unwrap_or(0);
                os_version = Some((a as u16, b as u8, c as u8));
            }
        }
        if os == OperatingSystem::Unknown && rest.contains(&"apple") {
            os = OperatingSystem::Darwin;
        }
        let format = match os {
            OperatingSystem::Darwin => BinaryFormat::MachO,
            OperatingSystem::Windows => BinaryFormat::Coff,
            _ => BinaryFormat::Elf,
        };
        Ok(Triple { arch, os, format, os_version, text: s.to_string() })
    }

    /// The triple of the machine running the compiler (used by tests/tools).
    pub fn host() -> Triple {
        let s = if cfg!(all(target_arch = "aarch64", target_vendor = "apple")) {
            "aarch64-apple-darwin"
        } else if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
            "aarch64-unknown-linux-gnu"
        } else if cfg!(all(target_arch = "x86_64", target_vendor = "apple")) {
            "x86_64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        Triple::parse(s).unwrap()
    }

    pub fn is_darwin(&self) -> bool {
        self.os == OperatingSystem::Darwin
    }
}

impl fmt::Display for Triple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parse() {
        let t = Triple::parse("aarch64-apple-darwin").unwrap();
        assert_eq!((t.arch, t.os, t.format), (Arch::Aarch64, OperatingSystem::Darwin, BinaryFormat::MachO));
        let t = Triple::parse("arm64-apple-macosx11.0.0").unwrap();
        assert_eq!(t.os_version, Some((11, 0, 0)));
        assert_eq!(t.format, BinaryFormat::MachO);
        let t = Triple::parse("x86_64-unknown-linux-gnu").unwrap();
        assert_eq!(t.format, BinaryFormat::Elf);
        assert!(Triple::parse("riscv64-unknown-linux").is_err());
    }
}
