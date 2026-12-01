int main(void) {
  int x = __wardstone_int(-2147483647 - 1, 0);
  int y = -x; /* WS: signed-overflow */
  return y / 2;
}
