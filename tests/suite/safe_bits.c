int main(void) {
  unsigned x = (unsigned)__wardstone_int(-2147483647, 2147483647);
  unsigned m = (x & 0xf0u) | 3u;
  int t[256] = {0};
  t[m] = 1;
  __wardstone_check((m & 1u) == 1u);
  __wardstone_check((m & 12u) == 0u);
  return t[m];
}
