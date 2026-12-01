int main(void) {
  int i = 0, buf[16];
  while (i < 64) { buf[i / 4] = i; i += 4; }
  __wardstone_check(i % 4 == 0);
  __wardstone_check(i == 64);
  return 0;
}
