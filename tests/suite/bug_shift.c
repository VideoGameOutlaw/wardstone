int main(void) {
  int s = __wardstone_int(0, 40);
  unsigned a = 1u << s; /* WS: invalid-shift */
  return (int)(a & 1u);
}
