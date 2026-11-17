#include <stdint.h>
typedef struct { uint64_t sum; double mix; } Pair;
Pair c_sysv(uint64_t a,uint64_t b,uint64_t c,uint64_t d,uint64_t e,uint64_t f,uint64_t g,uint64_t h,double x,double y) {
  return (Pair){a+b*2+c*3+d*4+e*5+f*6+g*7+h*8, x*2+y};
}
extern Pair rust_sysv(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,double,double);
Pair c_invoke_rust(void) { return rust_sysv(1,2,3,4,5,6,7,8,1.25,2.5); }
