#include <stdlib.h>
static char *make(int n) {
  char *p = malloc(n);
  if (!p) exit(0);
  return p;
}
int main(void) {
  char *p = make(4);
  p[3] = 1;
  free(p);
  char *q = make(8);
  q[7] = 2;
  int r = q[7];
  free(q);
  return r;
}
