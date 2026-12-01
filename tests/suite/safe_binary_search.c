int main(void) {
  int a[64];
  for (int i = 0; i < 64; i++) a[i] = 3 * i;
  int key = __wardstone_int(0, 200), lo = 0, hi = 63, found = -1;
  while (lo <= hi) {
    int mid = lo + (hi - lo) / 2;
    if (a[mid] == key) { found = mid; break; }
    if (a[mid] < key) lo = mid + 1; else hi = mid - 1;
  }
  return found >= 0;
}
