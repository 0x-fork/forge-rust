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
