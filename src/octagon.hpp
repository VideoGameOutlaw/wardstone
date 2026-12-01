// Octagons: constraints +-x +-y <= c over integers, as a difference-bound matrix with
// strong closure, tight integer closure and an incremental update.
#pragma once
#include "util.hpp"

namespace ws {

struct Octagon {
  static constexpr i64 INF = INT64_MAX;
  int n = 0;                  // variables
  std::vector<i64> m;         // (2n)^2 matrix; m[i][j] bounds V_i - V_j, V_2k = x_k, V_2k+1 = -x_k
  bool bottom = false;

  explicit Octagon(int vars = 0) : n(vars), m((size_t)(4 * vars * vars), INF) {
    for (int i = 0; i < 2 * n; i++) at(i, i) = 0;
  }
  i64& at(int i, int j) { return m[(size_t)(i * 2 * n + j)]; }
  i64 at(int i, int j) const { return m[(size_t)(i * 2 * n + j)]; }
  void close();                          // full strong closure with integer tightening
  // a*x + b*y <= c with a, b in {-1, 0, 1}; b == 0 for a unary constraint. Keeps closure.
  void add(int x, int a, int y, int b, i64 c);
  void forget(int x);
  void assignShift(int x, i64 lo, i64 hi);  // x := x + [lo, hi]
  void assignVar(int x, int sign, int y, i64 c);  // x := sign*y + c, y != x
  void setRange(int x, i64 lo, i64 hi);
  i64 upper(int x) const;                // INF when unbounded
  i64 lower(int x) const;                // -INF when unbounded
  i64 bound(int x, int a, int y, int b) const;  // smallest c with a*x + b*y <= c
  bool leq(const Octagon& o) const;
  Octagon join(const Octagon& o) const;
  Octagon meet(const Octagon& o) const;
  Octagon widen(const Octagon& o) const;
  bool contains(const std::vector<i128>& v) const;
  bool operator==(const Octagon& o) const { return bottom == o.bottom && m == o.m; }

 private:
  void tight(int i, int j, i64 c);       // one entry and its mirror, then incremental closure
};

}  // namespace ws
