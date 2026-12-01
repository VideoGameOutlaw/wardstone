int main(void) {
  int a[10];
  for (int i = 0; i <= 10; i++) a[i] = i; /* WS: out-of-bounds */
  return a[0];
}
