#include <stdlib.h>
/* A second call allocates at the same site; p must not be confused with the newer, larger block. */
static char *make(int n) {
  char *p = malloc(n);
  if (!p) exit(0);
  return p;
}
int main(void) {
  char *p = make(4);
  char *q = make(8);
  q[7] = 0;
  p[4] = q[7]; /* WS: out-of-bounds */
  return 0;
}
