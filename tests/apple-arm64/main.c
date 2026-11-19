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

struct LargePair { uint64_t a, b; };
extern uint64_t forge_spilled_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, struct LargePair, uint64_t);
extern double forge_calls_spilled_pair(void);

double c_spilled_pair(double a, double b, double c, double d, double e, double f, double g, struct Pair pair, double tail) {
    return a + b + c + d + e + f + g + 2 * pair.a + 3 * pair.b + 7 * tail;
}

int main(void) {
    _Atomic unsigned n = 9;
    struct Large value = forge_large(6, 3);
    return !(value.v[0] == 6 && value.v[1] == 3 && value.v[2] == 5 &&
             forge_pair((struct Pair){1.0, 2.5}) == 3.5 &&
             forge_stack(0, 0, 0, 0, 0, 0, 0, 0, 4, 9) == 13 &&
             forge_variadic(41) == 42 && forge_atomic(&n) == 9 && n == 10 &&
             forge_spilled_pair(1, 2, 3, 4, 5, 6, 7, (struct LargePair){8, 9}, 10) == 141 &&
             forge_calls_spilled_pair() == 141 && forge_asm() == 7);
}
