#include <stdlib.h>
int main(void) {
  int *p = malloc(40); /* WS: memory-leak */
  if (p) p[0] = 1;
  return 0;
}
