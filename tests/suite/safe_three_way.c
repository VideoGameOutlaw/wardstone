int main(void) {
  int a = __wardstone_int(0, 50), b = __wardstone_int(0, 50);
  int s = a + 2 * b;
  int t = s - 2 * b;
  __wardstone_check(t == a);
  return t;
}
