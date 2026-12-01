static int inc(int x) { return x + 1; }
static int dbl(int x) { return 2 * x; }
int main(void) {
  int (*f[2])(int) = {inc, dbl};
  int k = __wardstone_int(0, 1);
  int r = f[k](20);
  __wardstone_check(r >= 21 && r <= 40);
  return r;
}
