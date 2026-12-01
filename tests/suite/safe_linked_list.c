#include <stdlib.h>
struct node { int v; struct node *next; };
int main(void) {
  struct node a = {1, 0}, b = {2, &a}, c = {3, &b};
  int s = 0;
  for (struct node *p = &c; p; p = p->next) s |= p->v;
  return s;
}
