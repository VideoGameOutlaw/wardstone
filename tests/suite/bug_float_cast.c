int main(void) {
  double d = __wardstone_double(0.0, 1e10);
  return (int)d; /* WS: float-to-int-range */
}
