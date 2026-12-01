int main(void) {
  int *p = 0;
  for (int i = 0; i < 2; i++) {
    int x = i;
    if (p) return *p; /* WS: dangling-pointer */
    p = &x;
  }
  return 0;
}
