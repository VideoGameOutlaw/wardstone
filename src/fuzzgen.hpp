// Random C programs for the soundness campaign.
#pragma once
#include "util.hpp"

namespace ws {
struct Rng {
  u64 s;
  explicit Rng(u64 seed) : s(seed * 0x9E3779B97F4A7C15ull + 0x1234567) {}
  u64 next() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 0x2545F4914F6CDD1Dull; }
  int below(int n) { return (int)((next() >> 11) % (u64)n); }
  bool chance(int pct) { return below(100) < pct; }
};
struct GenOptions {
  int size = 12;          // statements per function
  int risk = 8;           // percent of unguarded dangerous operations
  bool floats = true, heap = true, pointers = true, recursion = true, strings = true;
  bool forClang = false;  // only constructs whose result every conforming compiler must agree on
  std::string prefix;     // prepended to every function and global name
};
std::string generate(u64 seed, const GenOptions& o);
// A long program of many functions, for timing.
std::string generateLarge(u64 seed, int lines);
}  // namespace ws
