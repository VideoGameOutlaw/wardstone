#include <string.h>
static void spoil(int *d) {
  int t[4];
  memcpy(d, t, sizeof t);
}
int main(void) {
  int a[100], n = __wardstone_int(4, 100);
  for (int i = 0; i < n; i++) a[i] = i;
  spoil(a);
  return a[__wardstone_int(0, 3)] > 0; /* WS: uninitialised-read */
}
