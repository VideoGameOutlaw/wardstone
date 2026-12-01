int main(void) {
  int x = 0, y = 0, n = __wardstone_int(0, 100);
  while (x < n) { x = x + 1; y = y + 2; }
  __wardstone_check(y == 2 * x);
  return y;
}
