union u { unsigned w; unsigned char c[4]; };
int main(void) {
  union u x;
  x.w = 0x01020304u;
  int s = x.c[0] + x.c[3];
  return s > 600;
}
