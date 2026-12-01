int main(void) {
  int n = __wardstone_int(0, 10);
  return 100 / (n - 5); /* WS: division-by-zero */
}
