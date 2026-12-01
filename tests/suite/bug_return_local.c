static int *f(void) { int x = 3; int *q = &x; return q; }
int main(void) {
  return *f(); /* WS: dangling-pointer */
}
