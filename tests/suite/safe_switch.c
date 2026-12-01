int f(int k) {
  switch (k) {
    case 0: return 1;
    case 1:
    case 2: k += 3; break;
    default: return 9;
  }
  return k;
}
int main(void) { int r = f(__wardstone_int(-3, 5)); __wardstone_check(r == 1 || r == 9 || (r >= 4 && r <= 5)); return 60 / r; } /* FALSE: assertion */
