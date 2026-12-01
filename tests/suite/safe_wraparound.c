int main(void) {
  unsigned char c = 250;
  c += 10;
  __wardstone_check(c == 4);
  unsigned u = 0;
  u--;
  __wardstone_check(u == 4294967295u);
  short s = (short)40000;
  __wardstone_check(s == -25536);
  return 0;
}
