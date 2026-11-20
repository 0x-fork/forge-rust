//! The arithmetic fixtures use raw IR register pairs internally. At the C
//! boundary, MinGW passes __int128 by address, returns it in xmm0, and
//! returns the fixtures' two-field structs through a hidden result pointer.

use forge::ir::{
    AbiParam, Linkage, Type,
    parse::parse_module,
    print::{module_to_string, sig_to_string},
};
use std::borrow::Cow;
use std::fmt::Write;

pub fn c_fixture(source: &str) -> Cow<'_, str> {
    if super::test_triple() != "x86_64-pc-windows-gnu" {
        return Cow::Borrowed(source);
    }
    let mut module = parse_module(source).unwrap();
    let mut wrappers = String::new();
    for (decl, body) in module.decls.funcs.iter_mut().zip(&mut module.bodies) {
        let raw = &decl.sig;
        let pair = raw.returns.len() == 2;
        if !pair
            && !raw
                .params
                .iter()
                .chain(&raw.returns)
                .any(|p| p.ty == Type::I128)
        {
            continue;
        }
        let name = decl.name.clone();
        let inner = format!("raw_{name}");
        let mut c = raw.clone();
        for p in &mut c.params {
            if p.ty == Type::I128 {
                *p = AbiParam::new(Type::PTR);
            }
        }
        if pair {
            // All pair fixtures have a 64-bit first field, and a 32- or 64-bit second.
            assert_eq!(raw.returns[0].ty.bytes(), 8);
            assert!(matches!(raw.returns[1].ty.bytes(), 4 | 8));
            c.params.insert(0, AbiParam::sret());
            c.returns.clear();
        } else if c.returns[0].ty == Type::I128 {
            c.returns[0] = AbiParam::new(Type::V128);
        }
        let c_sig = sig_to_string(&c);
        if let Some(body) = body {
            decl.name = inner.clone();
            body.name = inner.clone();
            decl.linkage = Linkage::Local;
            let mut params = Vec::new();
            let mut args = Vec::new();
            let mut loads = String::new();
            if pair {
                params.push("out: ptr".to_string());
            }
            for (i, p) in raw.params.iter().enumerate() {
                if p.ty == Type::I128 {
                    params.push(format!("p{i}: ptr"));
                    writeln!(loads, "  a{i} = load.i128 p{i}").unwrap();
                } else {
                    params.push(format!("a{i}: {}", p.ty));
                }
                args.push(format!("a{i}"));
            }
            writeln!(
                wrappers,
                "func @{name}{c_sig} export {{\nblock0({}):\n{loads}  {} = call @{inner}({})",
                params.join(", "),
                if pair { "x, y" } else { "x" },
                args.join(", ")
            )
            .unwrap();
            if pair {
                wrappers.push_str("  store x, out\n  store y, out+8\n  return\n}\n");
            } else if raw.returns[0].ty == Type::I128 {
                wrappers.push_str("  v = bitcast.v128 x\n  return v\n}\n");
            } else {
                wrappers.push_str("  return x\n}\n");
            }
        } else {
            // The pair-returning C fixture functions take no parameters.
            assert!(pair && raw.params.is_empty());
            decl.name = inner.clone();
            let raw_sig = sig_to_string(raw);
            writeln!(wrappers, "decl @{name}{c_sig} import\nfunc @{inner}{raw_sig} local {{\n  ss0 = slot 16 align 8\nblock0:").unwrap();
            writeln!(wrappers, "  p = stack_addr ss0\n  call @{name}(p)\n  x = load.{} p\n  y = load.{} p+8\n  return x, y\n}}",
                     raw.returns[0].ty, raw.returns[1].ty).unwrap();
        }
    }
    Cow::Owned(module_to_string(&module) + &wrappers)
}
