export type Example = { name: string; text: string; domain?: "interval" | "octagon" };
export const EXAMPLES: Example[] = [
  { name: "Two counters", domain: "octagon", text: `int n = input(0, 20);
int i = 0;
int j = 0;
while (i < n) {
  i = i + 1;
  j = j + 1;
}
assert(i == j);
assert(j <= 20);
` },
  { name: "A simple loop", domain: "interval", text: `int x = 0;
while (x < 40) {
  x = x + 3;
}
assert(x >= 40);
assert(x <= 42);
` },
  { name: "Meeting in the middle", domain: "octagon", text: `int lo = 0;
int hi = input(0, 60);
while (lo < hi) {
  lo = lo + 1;
  hi = hi - 1;
}
assert(lo - hi <= 1);
assert(lo + hi <= 60);
` },
  { name: "Absolute difference", domain: "octagon", text: `int a = input(-50, 50);
int b = input(-50, 50);
int d = 0;
if (a < b) {
  d = b - a;
} else {
  d = a - b;
}
assert(d >= 0);
assert(d <= 100);
` },
  { name: "A real overflow", domain: "interval", text: `int x = 1;
int k = input(0, 40);
while (k > 0) {
  x = x * 2;
  k = k - 1;
}
` },
  { name: "Division guarded too late", domain: "octagon", text: `int n = input(-5, 5);
int q = 100 / (n - 3);
if (n > 0) {
  q = q / n;
}
` },
  { name: "Nested loops", domain: "octagon", text: `int n = 12;
int i = 0;
int j = 0;
while (i < n) {
  j = i;
  while (j < n) {
    j = j + 1;
  }
  assert(j >= i);
  i = i + 1;
}
assert(i == 12);
` },
];
