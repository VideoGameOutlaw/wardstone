int main(void) {
  int m[12][12];
  for (int i = 0; i < 12; i++) for (int j = 0; j < 12; j++) m[i][j] = i ^ j;
  int t = 0;
  for (int i = 0; i < 12; i++) t |= i;
  return t;
}
