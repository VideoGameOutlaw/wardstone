int main(void) {
  int a[10] = {0}, i = __wardstone_int(-100, 100);
  int in = i >= 0;
  int below = i < 10;
  if (in && below) a[i] = 1;
  return a[0];
}
