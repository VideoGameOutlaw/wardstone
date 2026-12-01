#include <string.h>
#include <stdio.h>
int main(void) {
  char a[16], b[32];
  strcpy(a, "wardstone");
  strcpy(b, a);
  strcat(b, "-");
  __wardstone_check(strlen(a) == 9);
  __wardstone_check(strlen(b) == 10);
  snprintf(a, sizeof a, "%d", __wardstone_int(0, 9));
  puts(a);
  return (int)strlen(a);
}
