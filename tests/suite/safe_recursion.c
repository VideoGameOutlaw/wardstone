static int depth(int n) { if (n <= 0) return 0; int r = depth(n - 1); return r < 100 ? r + 1 : 100; }
int main(void) { int d = depth(__wardstone_int(0, 50)); __wardstone_check(d >= 0 && d <= 100); return d; }
