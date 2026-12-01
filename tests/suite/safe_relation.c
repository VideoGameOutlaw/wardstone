int main(void) {
  int x = __wardstone_int(-1000, 1000), y = __wardstone_int(-1000, 1000);
  if (x < y) {
    int d = y - x;
    __wardstone_check(d > 0);
    return 100 / d;
  }
  return 0;
}
