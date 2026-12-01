static void set(int *p, int v) { *p = v; }
static int get(const int *p) { return *p; }
int main(void) {
  int x, y;
  set(&x, 5);
  set(&y, 0);
  __wardstone_check(get(&x) == 5);
  return 10 / get(&x) + get(&y);
}
