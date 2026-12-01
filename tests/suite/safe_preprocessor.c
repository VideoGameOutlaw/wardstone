#define SQ(x) ((x) * (x))
#define CAT(a, b) a##b
#define N 4
#if defined(N) && N * N == 16
static int CAT(va, lue) = SQ(N);
#else
#error wrong
#endif
int main(void) { __wardstone_check(value == 16); return 0; }
