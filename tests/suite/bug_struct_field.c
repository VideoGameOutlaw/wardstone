struct s { int a[2]; int b; };
int main(void) {
  struct s x = {{1, 2}, 3};
  int i = __wardstone_int(0, 2);
  return x.a[i]; /* WS: out-of-bounds */
}
