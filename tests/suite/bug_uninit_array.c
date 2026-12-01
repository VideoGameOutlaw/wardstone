int main(void) {
  int a[200], n = __wardstone_int(0, 150);
  for (int i = 0; i < n; i++) a[i] = i;
  return a[180]; /* WS: uninitialised-read */
}
