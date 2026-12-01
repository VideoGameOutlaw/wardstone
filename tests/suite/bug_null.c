int main(void) {
  int x = 1, *p = __wardstone_int(0, 1) ? &x : 0;
  return *p; /* WS: null-dereference */
}
