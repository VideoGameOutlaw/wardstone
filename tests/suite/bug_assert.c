#include <assert.h>
int main(void) {
  int x = __wardstone_int(0, 10);
  int y = x * x;
  assert(y < 100); /* WS: assertion */
  return y;
}
