#include <stdlib.h>
int main(void) {
  int n = __wardstone_taint();
  int k = n / 2;
  __wardstone_sink(k); /* WS: tainted-sink */
  __wardstone_sink(3);
  return 0;
}
