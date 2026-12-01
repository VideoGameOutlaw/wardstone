#include <stdlib.h>
int main(void) {
  char *p = malloc(8);
  if (!p) return 1;
  free(p);
  free(p); /* WS: double-free */
  return 0;
}
