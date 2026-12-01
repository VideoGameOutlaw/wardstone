#include <stdlib.h>
int main(void) {
  int *p;
  {
    int x = 1;
    p = &x;
    *p = 2;
  }
  free(p); /* WS: invalid-free */
  return 0;
}
