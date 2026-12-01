int main(void) {
  int a = __wardstone_int(1, 1000), b = __wardstone_int(1, 1000);
  while (b != 0) { int t = a % b; a = b; b = t; }
  __wardstone_check(a >= 0);
  return a;
}
