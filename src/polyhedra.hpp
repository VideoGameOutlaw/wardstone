// Closed convex polyhedra by the double description method over exact integers.
// A row (c0, c1, ..., cd) as a constraint means c0 + c1*x1 + ... >= 0; as a generator
// it is the point (c1/c0, ...) when c0 > 0 and a ray when c0 == 0.
#pragma once
#include "util.hpp"

namespace ws {

using Row = std::vector<i128>;
struct PolyOverflow {};

struct Poly {
  int d = 0;
  std::vector<Row> eqs, ineqs;    // constraints
  std::vector<Row> lines, rays;   // generators
  bool bottom = false;

  explicit Poly(int dim = 0);
  void addConstraint(const Row& r, bool eq);          // r . (1,x) >= 0 or == 0
  void forget(int x);
  void assign(int x, const Row& e);                   // x := e . (1,x)
  Poly join(const Poly& o) const;
  Poly widen(const Poly& o) const;
  bool leq(const Poly& o) const;
  // Bounds of e . (1,x); returns false when unbounded in that direction. Value = num/den.
  bool maxOf(const Row& e, i128& num, i128& den) const;
  bool contains(const std::vector<i128>& p) const;
  void setTop();
  bool isTop() const { return !bottom && eqs.empty() && ineqs.size() <= 1; }
  std::string str(const std::vector<std::string>& names) const;

 private:
  void consFromGens();
  void finish();
};

// Generators of the cone { y : eq.y == 0, ineq.y >= 0 } as (lines, rays).
void cone(int dim, const std::vector<Row>& eqs, const std::vector<Row>& ineqs, std::vector<Row>& lines, std::vector<Row>& rays);

}  // namespace ws
