//! Compact unwind: C++ exceptions thrown through Forge-compiled frames must
//! unwind correctly and restore callee-saved registers.

mod common;

#[test]
fn exceptions_unwind_through_forge_frames() {
    require_cc!();
    // @outer keeps many values live across the call (callee-saved x19-x28 and
    // d8-d15), has a large frame, and calls @middle, which calls the C++
    // thrower. The C++ caller checks that its own callee-saved state survives.
    let n = 14;
    let nf = 10;
    let mut ir = String::from("decl @thrower(i64) -> i64 import\n");
    ir += "func @middle(i64) -> i64 export {\n  ss0 = slot 5000 align 16\nblock0(a: i64):\n  p = stack_addr ss0\n  store a, p+4992\n  r = call @thrower(a)\n  l = load.i64 p+4992\n  s = iadd r, l\n  return s\n}\n";
    ir += "func @outer(i64, f64) -> i64 export {\nblock0(a: i64, fa: f64):\n";
    for k in 0..n {
        ir += &format!("  k{k} = iconst.i64 {}\n  x{k} = imul a, k{k}\n", k + 3);
    }
    for k in 0..nf {
        ir += &format!("  fk{k} = fconst.f64 {:#x}\n  f{k} = fmul fa, fk{k}\n", (k as f64 + 0.5).to_bits());
    }
    ir += "  r = call @middle(a)\n";
    let mut prev = "r".to_string();
    for k in 0..n {
        ir += &format!("  s{k} = iadd {prev}, x{k}\n");
        prev = format!("s{k}");
    }
    let mut fp = "fa".to_string();
    for k in 0..nf {
        ir += &format!("  g{k} = fadd {fp}, f{k}\n");
        fp = format!("g{k}");
    }
    ir += &format!("  gi = ftos_sat.i64 {fp}\n  res = iadd {prev}, gi\n  return res\n}}\n");
    let cpp = r#"
#include <cstdio>
#include <cstdint>
#include <stdexcept>
extern "C" int64_t outer(int64_t, double);
extern "C" int64_t thrower(int64_t a) {
  if (a == 13) throw std::runtime_error("boom");
  return a * 2;
}
__attribute__((noinline)) static int64_t work(int64_t a) {
  // Values live across the call in callee-saved registers of this frame.
  volatile int64_t v1 = a * 3, v2 = a * 5;
  double d1 = a * 0.5, d2 = a * 0.25;
  int64_t r1 = v1 + 7, r2 = v2 + 11;
  try {
    int64_t r = outer(a, 2.0);
    return r;
  } catch (const std::exception &e) {
    std::printf("caught %s %lld %lld %.2f %.2f\n", e.what(), (long long)(r1 + v1), (long long)(r2 + v2), d1 + 1, d2 + 1);
    return -1;
  }
}
int main() {
  int64_t ok = work(5);
  std::printf("%lld\n", (long long)ok);
  work(13);
  std::printf("%lld\n", (long long)work(6));
  return 0;
}
"#;
    let out = common::run_cpp("unwind", &ir, cpp);
    // outer(5, 2.0): r = middle(5) = thrower(5) + 5 = 15; + sum x_k (5*(k+3))
    let sx: i64 = (0..n).map(|k| 5 * (k as i64 + 3)).sum();
    let g: f64 = (0..nf).fold(2.0, |acc, k| acc + 2.0 * (k as f64 + 0.5));
    let want5 = 15 + sx + g as i64;
    let sx6: i64 = (0..n).map(|k| 6 * (k as i64 + 3)).sum();
    let want6 = 18 + sx6 + g as i64;
    assert_eq!(out, format!("{want5}\ncaught boom 85 141 7.50 4.25\n{want6}\n"));
}
