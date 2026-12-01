#include <string.h>
struct p { int a[40]; };
int main(void) {
  struct p x, y;
  memset(&x, 0, sizeof x);
  memcpy(&y, &x, sizeof y);
  return y.a[17];
}
