#include <stdlib.h>
int main(void) {
  int n = __wardstone_int(1, 1000);
  int *p = malloc(n * sizeof(int));
  if (!p) return 1;
  for (int i = 0; i < n; i++) p[i] = i;
  int last = 0;
  for (int i = 0; i < n; i++) last = p[i];
  free(p);
  return last > 100;
}
