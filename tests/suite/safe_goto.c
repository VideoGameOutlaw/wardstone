int main(void) {
  int i = 0, s = 0;
again:
  s += 2;
  i++;
  if (i < 5) goto again;
  __wardstone_check(i == 5 && s == 10);
  return s;
}
