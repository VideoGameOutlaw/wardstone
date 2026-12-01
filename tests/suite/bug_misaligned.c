int main(void) {
  int a[4] = {0};
  char *c = (char *)a;
  int *p = (int *)(c + 2);
  return *p; /* WS: misaligned-access */
}
