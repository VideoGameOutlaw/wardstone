static int f(int x) { if (x > 0) return 1; }
int main(void) {
  return f(__wardstone_int(-1, 1)); /* WS: missing-return */
}
