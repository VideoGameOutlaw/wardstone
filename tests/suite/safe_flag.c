int main(void) {
  int x = 7;
  int *p = 0;
  int ok = 0;
  if (__wardstone_int(0, 1)) { p = &x; ok = 1; }
  if (ok) return *p;
  return 0;
}
