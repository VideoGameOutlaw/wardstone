int main(void) {
  int s = 0;
  for (int i = 0; i < 1000; i++) s += i; /* FALSE: signed-overflow */
  return s;
}
