int main(void) {
  int x = __wardstone_int(0, 1000000), y = __wardstone_int(0, 1000000);
  int a[10] = {0};
  if (x == 41733) if (y == x + 7) a[y - 41730] = 1; /* WS: out-of-bounds */
  return a[0];
}
