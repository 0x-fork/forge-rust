mod common;

#[test]
fn add_and_branch() {
    require_cc!();
    let ir = r#"
func @add(i64, i64) -> i64 export {
block0(v0: i64, v1: i64):
  v2 = iadd v0, v1
  return v2
}
func @max(i64, i64) -> i64 export {
block0(v0: i64, v1: i64):
  v2 = icmp sgt v0, v1
  brif v2, block1, block2
block1:
  return v0
block2:
  return v1
}
func @sum(i64) -> i64 export {
block0(v0: i64):
  v1 = iconst.i64 0
  jump block1(v1, v1)
block1(v2: i64, v3: i64):
  v4 = icmp slt v2, v0
  brif v4, block2, block3
block2:
  v5 = iadd v3, v2
  v6 = iconst.i64 1
  v7 = iadd v2, v6
  jump block1(v7, v5)
block3:
  return v3
}
"#;
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int64_t add(int64_t, int64_t);
int64_t max(int64_t, int64_t);
int64_t sum(int64_t);
int main() {
  printf("%lld %lld %lld %lld\n", add(40, 2), max(-3, 7), max(9, 2), sum(100));
  return 0;
}
"#;
    assert_eq!(common::run("add", ir, c), "42 7 9 4950\n");
}

/// The moves of an inner loop's exit edge that goes back to the outer loop's
/// header are emitted out of line: the inner loop's test falls through into
/// its body instead of jumping over them every iteration. Nothing falls
/// into them, so they then stand right after the jump to them (the inner
/// loop's exit), which is gone.
#[test]
fn inner_loop_exit_edge_to_the_outer_header_is_out_of_line() {
    require_cc!();
    let ir = r#"
func @nest(i64) -> i64 export {
block0(v0: i64):
  v1 = iconst.i64 0
  jump block1(v1, v1)
block1(v2: i64, v3: i64):
  v4 = icmp ult v2, v0
  brif v4, block2, block5
block2:
  v5 = iconst.i64 1
  v6 = iadd v2, v5
  jump block3(v1, v3)
block3(v7: i64, v8: i64):
  v9 = icmp ult v7, v0
  brif v9, block4, block1(v6, v8)
block4:
  v10 = imul v7, v2
  v11 = bxor v8, v10
  v12 = iadd v7, v5
  jump block3(v12, v11)
block5:
  return v3
}
"#;
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int64_t nest(int64_t);
int main() {
  printf("%lld %lld %lld\n", nest(0), nest(5), nest(100));
  return 0;
}
"#;
    for opt in [forge::OptLevel::O0, forge::OptLevel::O2] {
        assert_eq!(common::run_opt("nest", ir, c, opt), "0 28 13452\n", "{opt:?}");
    }
    let obj = common::tmpdir().join(format!("nest-dis-{}.o", std::process::id()));
    std::fs::write(&obj, common::compile_ir(ir, forge::OptLevel::O2)).unwrap();
    let dis = common::disasm(&obj);
    // (No disassembler: nothing to check.)
    if !dis.is_empty() {
        // The inner loop's test branches back to its body and falls out
        // into the edge's moves and their jump back to the outer header:
        // with the jump into the inner loop, at most two `b` in all (one
        // when the inner loop's test is copied ahead of its entry).
        let lines: Vec<&str> = dis.lines().filter(|l| l.contains('\t')).collect();
        let test = lines.iter().rposition(|l| l.contains("\tb.")).unwrap();
        assert!(lines[test + 1].contains("\tmov\t") && lines[test + 2].contains("\tb\t"), "exit edge after the inner loop:\n{dis}");
        assert!(dis.matches("\tb\t").count() <= 2, "no jump to the exit edge:\n{dis}");
    }
}

/// `for x in &v { sum += x.a; other += x.b }`: the iterator advances its
/// pointer first. The element is read through the advanced pointer
/// (`bump`), and the first field's load absorbs the increment: one
/// post-index load, no `add` and no `mov` on the back edge.
#[test]
fn an_iterator_step_is_a_post_index_load() {
    require_cc!();
    let ir = r#"
func @sum(i64, i64) -> i64 export {
block0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jump block1(v0, v2)
block1(v3: i64, v4: i64):
  v5 = icmp eq v3, v1
  brif v5, block3, block2
block2:
  v6 = iconst.i64 16
  v7 = iadd v3, v6
  v8 = load.i64 v3
  v9 = load.i64 v3+8
  v10 = iadd v4, v8
  v11 = bxor v10, v9
  jump block1(v7, v11)
block3:
  return v4
}
"#;
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int64_t sum(int64_t *, int64_t *);
int main() {
  int64_t a[8] = {1, 2, 3, 4, 5, 6, 7, 9};
  printf("%lld %lld %lld\n", sum(a, a), sum(a, a + 2), sum(a, a + 8));
  return 0;
}
"#;
    for opt in [forge::OptLevel::O0, forge::OptLevel::O2, forge::OptLevel::O3] {
        assert_eq!(common::run_opt("sum", ir, c, opt), "0 3 1\n", "{opt:?}");
    }
    let obj = common::tmpdir().join(format!("sum-dis-{}.o", std::process::id()));
    std::fs::write(&obj, common::compile_ir(ir, forge::OptLevel::O2)).unwrap();
    let dis = common::disasm(&obj);
    // (No disassembler, or another target: nothing to check.)
    if !dis.is_empty() && cfg!(target_arch = "aarch64") && std::env::var_os("FORGE_TEST_TRIPLE").is_none() {
        // The loop: from its first instruction to the branch back.
        let lines: Vec<&str> = dis.lines().filter(|l| l.contains('\t')).collect();
        let back = lines.iter().rposition(|l| l.contains("\tb.")).unwrap();
        let first = lines.iter().position(|l| l.contains("\tb.")).unwrap() + 1;
        let body = lines[first..back].join("\n");
        assert!(body.contains("], #0x10"), "post-index load:\n{dis}");
        assert!(!body.contains("\tmov\t"), "no move in the loop:\n{dis}");
        assert_eq!(body.matches("\tadd\t").count(), 1, "only the sum's add:\n{dis}");
    }
}

/// Adjacent 32-bit loads and stores off one base become `ldp w`/`stp w`.
#[test]
fn adjacent_32_bit_accesses_are_paired() {
    require_cc!();
    let ir = r#"
func @swap32(i64, i64) export {
block0(v0: i64, v1: i64):
  v2 = load.i32 v0
  v3 = load.i32 v0+4
  store v3, v1
  store v2, v1+4
  return
}
func @far32(i64, i64) export {
block0(v0: i64, v1: i64):
  v2 = load.i32 v0+1024
  v3 = load.i32 v0+1028
  store v2, v1+2000
  store v3, v1+2004
  return
}
"#;
    let c = r#"
#include <stdio.h>
#include <stdint.h>
void swap32(uint32_t *, uint32_t *);
void far32(uint32_t *, uint32_t *);
int main() {
  uint32_t a[2] = {0x80000001u, 7}, b[2] = {0, 0};
  static uint32_t big[600], out[600];
  swap32(a, b);
  big[256] = 11; big[257] = 0xfffffff0u;
  far32(big, out);
  printf("%u %u %u %u\n", b[0], b[1], out[500], out[501]);
  return 0;
}
"#;
    for opt in [forge::OptLevel::O0, forge::OptLevel::O2] {
        assert_eq!(common::run_opt("pair32", ir, c, opt), "7 2147483649 11 4294967280\n", "{opt:?}");
    }
    let dis = common::disasm_ir(ir);
    if !dis.is_empty() {
        assert!(dis.contains("ldp\tw") && dis.contains("stp\tw"), "32-bit accesses should pair:\n{dis}");
    }
}

/// A narrow block param that only receives zero-extended values (constants
/// here: a drop flag) is tested without masking it first.
#[test]
fn flag_params_are_tested_without_a_mask() {
    require_cc!();
    let ir = r#"
decl @c_side(i64) -> i64 import
func @flags(i64, i64) -> i64 export {
block0(a: i64, n: i64):
  z = iconst.i64 0
  c = icmp eq a, z
  brif c, block1, block2
block1:
  k1 = iconst.i8 0
  jump block3(k1)
block2:
  k2 = iconst.i8 -1
  jump block3(k2)
block3(f: i8):
  r = call @c_side(n)
  brif f, block4, block5
block4:
  h = iconst.i64 100
  s = iadd r, h
  return s
block5:
  return r
}
"#;
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int64_t flags(int64_t, int64_t);
int64_t c_side(int64_t x) { return x * 3; }
int main(void) { printf("%lld %lld\n", flags(0, 5), flags(7, 5)); return 0; }
"#;
    for opt in [forge::OptLevel::O0, forge::OptLevel::O2] {
        assert_eq!(common::run_opt("flags", ir, c, opt), "15 115\n", "{opt:?}");
    }
    let dis = common::disasm_ir(ir);
    if dis.contains("x29") {
        assert!(!dis.contains("tst\t"), "the flag needs no mask:\n{dis}");
        assert!(dis.contains("cbz\tw") || dis.contains("cbnz\tw"), "one branch on the flag:\n{dis}");
    }
}
