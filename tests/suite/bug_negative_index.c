int main(void) {
  int a[4] = {1, 2, 3, 4}, i = __wardstone_int(-1, 3);
  return a[i]; /* WS: out-of-bounds */
}
