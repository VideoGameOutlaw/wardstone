int main(void) {
  int a[100];
  for (int i = 0; i < 100; i++) a[i] = 2 * i;
  return a[99] - a[0];
}
