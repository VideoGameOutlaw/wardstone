int main(void) {
  int x;
  if (__wardstone_int(0, 1)) x = 1;
  return x; /* WS: uninitialised-read */
}
