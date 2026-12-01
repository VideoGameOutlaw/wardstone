import type { Example } from "../src/examples.ts";
// Extra programs for the comparison with the C++ analyser.
export const PROGRAMS: Example[] = [
  { name: "straight", text: "int a = input(2, 9);\nint b = a * 3 - 4;\nint c = b / 2;\nint d = b % 5;\n" },
  { name: "down", text: "int n = input(0, 100);\nwhile (n > 0) { n = n - 1; }\n" },
  { name: "branch", text: "int x = input(-20, 20);\nint y = 0;\nif (x >= 0) { y = x; } else { y = -x; }\n" },
  { name: "assume", text: "int x = input(-100, 100);\nint y = input(-100, 100);\nassume(x + y <= 10);\nassume(x - y >= 3);\nassume(y >= 0);\n" },
  { name: "guard", text: "int x = input(0, 1000);\nint y = 0;\nif (x * 2 < 30) { y = x + 1; }\n" },
  { name: "two loops", text: "int i = 0;\nwhile (i < 10) { i = i + 1; }\nint j = i;\nwhile (j < 25) { j = j + 4; }\n" },
  { name: "neq", text: "int i = 0;\nwhile (i != 10) { i = i + 1; }\n" },
  { name: "negative", text: "int a = input(-9, -2);\nint b = a / 2;\nint c = a % 3;\nint d = a * a;\n" },
];
