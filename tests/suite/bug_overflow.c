int main(void) {
  int x = __wardstone_int(0, 2147483647);
  return x + 1; /* WS: signed-overflow */
}
