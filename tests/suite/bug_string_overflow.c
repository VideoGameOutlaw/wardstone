#include <string.h>
int main(void) {
  char b[5];
  strcpy(b, "hello"); /* WS: out-of-bounds */
  return b[0];
}
