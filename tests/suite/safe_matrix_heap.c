#include <stdlib.h>
int main(void) {
  int *m = calloc(64, sizeof(int));
  if (m == 0) return 1;
  for (int i = 0; i < 64; i++) m[i] += i;
  int r = m[10];
  free(m);
  return r;
}
