#include <math.h>
int main(void) {
  double d = __wardstone_double(-1.0, 1.0);
  return sqrt(d) > 0.5; /* WS: float-nan */
}
