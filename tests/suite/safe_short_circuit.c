int main(void) {
  int x = 3, *p = __wardstone_int(0, 1) ? &x : 0;
  if (p && *p == 3) return 1;
  return 0;
}
