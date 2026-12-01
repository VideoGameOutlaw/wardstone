#include <stdlib.h>
int main(void) {
  for (int i = 0; i < 100; i++) {
    int *p = malloc(sizeof(int));
    if (!p) return 1;
    *p = i;
    free(p);
  }
  return 0;
}
