#include <string.h>
/* Copying uninitialised bytes over an initialised prefix. */
int main(void) {
  int a[100], t[4], n = __wardstone_int(4, 100);
  for (int i = 0; i < n; i++) a[i] = i;
  memcpy(a, t, sizeof t);
  return a[__wardstone_int(0, 3)] > 0; /* WS: uninitialised-read */
}
