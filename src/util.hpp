// Shared helpers: 128-bit integers, source locations, diagnostics, JSON text.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iterator>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace ws {

using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128;
using u128 = unsigned __int128;

struct Loc {
  int file = 0, line = 0, col = 0;
  bool operator<(const Loc& o) const {
    if (file != o.file) return file < o.file;
    if (line != o.line) return line < o.line;
    return col < o.col;
  }
  bool operator==(const Loc& o) const { return file == o.file && line == o.line && col == o.col; }
};

struct CompileError : std::runtime_error {
  Loc loc;
  CompileError(Loc l, const std::string& m) : std::runtime_error(m), loc(l) {}
};

std::string str128(i128 v);
std::string jsonStr(const std::string& s);
std::string htmlEsc(const std::string& s);
std::string fmtDouble(double d);
std::string readFile(const std::string& path, bool& ok);

inline i128 pow2(int n) { return (i128)1 << n; }

}  // namespace ws
