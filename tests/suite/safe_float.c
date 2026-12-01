#include <math.h>
int main(void) {
  double x = __wardstone_double(1.0, 4.0);
  double y = sqrt(x) + 1.0 / x;
  __wardstone_check(y >= 1.0 && y <= 3.1);
  int k = (int)(x * 10.0);
  __wardstone_check(k >= 9 && k <= 40);
  return k;
}
