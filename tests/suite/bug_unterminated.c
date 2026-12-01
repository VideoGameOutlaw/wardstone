#include <string.h>
int main(void) {
  char b[4];
  strncpy(b, "wardstone", 4);
  return (int)strlen(b); /* WS: out-of-bounds */
}
