#include <stdlib.h>
int main(void) {
  int x = 0;
  int *p = &x;
  free(p); /* WS: invalid-free */
  return 0;
}
