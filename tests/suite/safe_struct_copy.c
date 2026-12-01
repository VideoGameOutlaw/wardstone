struct in { int x, y; };
struct s { char tag; struct in q; unsigned b : 3; int c : 5; double d; };
struct s mk(int v) { struct s r = {'a', {v, v + 1}, 5, -3, 1.5}; return r; }
int main(void) {
  struct s a = mk(4), b;
  b = a;
  b.b += 1;
  b.c--;
  __wardstone_check(b.q.y == 5 && b.b == 6 && b.c == -4 && b.tag == 'a');
  return 0;
}
