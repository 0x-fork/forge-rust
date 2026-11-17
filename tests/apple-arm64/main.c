#include <stdarg.h>
#include <stdint.h>

struct Large { uint64_t v[3]; };
struct Pair { double a, b; };
extern double forge_pair(struct Pair);
extern struct Large forge_large(uint64_t, uint64_t);
extern unsigned forge_stack(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t, uint8_t);
extern int forge_variadic(int);
extern unsigned forge_atomic(_Atomic unsigned *);
extern int forge_asm(void);

int c_variadic(int tag, ...) {
    va_list args;
    va_start(args, tag);
    int x = va_arg(args, int);
    va_end(args);
    return tag + x;
}

int main(void) {
    _Atomic unsigned n = 9;
    struct Large value = forge_large(6, 3);
    return !(value.v[0] == 6 && value.v[1] == 3 && value.v[2] == 5 &&
             forge_pair((struct Pair){1.0, 2.5}) == 3.5 &&
             forge_stack(0, 0, 0, 0, 0, 0, 0, 0, 4, 9) == 13 &&
             forge_variadic(41) == 42 && forge_atomic(&n) == 9 && n == 10 &&
             forge_asm() == 7);
}
