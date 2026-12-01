// Reduced product of intervals, congruences and known bits over mathematical integers.
// Every value lies in [-2^63, 2^64), so a 64-bit two's-complement pattern identifies
// it once its sign is known.
#pragma once
#include "ast.hpp"

namespace ws {

// Deliberate faults, used by the test suite to show that fuzzing notices unsound code.
extern int plantedBug;
// When set, congruences and known bits are dropped, which certificates rely on.
extern bool plainIntervals;

struct IntVal {
  i128 lo = 1, hi = 0;   // empty when lo > hi
  i128 m = 1, r = 0;     // x = r (mod m); m == 0 means exactly r
  u64 z = 0, o = 0;      // bits known to be zero, bits known to be one

  static IntVal bot() { return {}; }
  static IntVal range(i128 lo, i128 hi);
  static IntVal cst(i128 v) { return range(v, v); }
  static IntVal ofType(const Type* t) { return range(t->minVal(), t->maxVal()); }
  bool isBot() const { return lo > hi; }
  bool isCst() const { return lo == hi; }
  bool contains(i128 v) const;
  bool leq(const IntVal& b) const;
  bool operator==(const IntVal& b) const { return lo == b.lo && hi == b.hi && m == b.m && r == b.r && z == b.z && o == b.o; }
  IntVal join(const IntVal& b) const;
  IntVal meet(const IntVal& b) const;
  IntVal widen(const IntVal& b, const std::vector<i128>& thr) const;
  void reduce();
  std::string str() const;
};

IntVal iAdd(const IntVal& a, const IntVal& b);
IntVal iSub(const IntVal& a, const IntVal& b);
IntVal iNeg(const IntVal& a);
IntVal iNot(const IntVal& a);
IntVal iMul(const IntVal& a, const IntVal& b);
IntVal iDiv(const IntVal& a, const IntVal& b);  // C division, divisor without zero
IntVal iMod(const IntVal& a, const IntVal& b);
IntVal iShl(const IntVal& a, const IntVal& b);  // mathematical a * 2^b, 0 <= b < 64
IntVal iShr(const IntVal& a, const IntVal& b);
IntVal iAnd(const IntVal& a, const IntVal& b);
IntVal iOr(const IntVal& a, const IntVal& b);
IntVal iXor(const IntVal& a, const IntVal& b);
IntVal iWrap(const IntVal& a, const Type* t);   // conversion to an integer type
bool iFits(const IntVal& a, const Type* t);
// 1 = always, 0 = never, -1 = unknown
int iCmp(Op op, const IntVal& a, const IntVal& b);
// Narrows a and b under the assumption "a op b".
void iAssume(Op op, IntVal& a, IntVal& b);
Op negOp(Op op);
Op swapOp(Op op);

struct FloatVal {
  double lo = 1, hi = -1;
  bool nan = false;
  static FloatVal range(double l, double h, bool n = false) { FloatVal f; f.lo = l; f.hi = h; f.nan = n; return f; }
  static FloatVal top(bool n = true);
  bool empty() const { return !(lo <= hi); }
  bool isBot() const { return empty() && !nan; }
  bool contains(double d) const;
  bool leq(const FloatVal& b) const { return (empty() || (b.lo <= lo && hi <= b.hi)) && (!nan || b.nan); }
  FloatVal join(const FloatVal& b) const;
  FloatVal meet(const FloatVal& b) const;
  FloatVal widen(const FloatVal& b) const;
  std::string str() const;
};
// Results are rounded outwards; inf reports whether a finite operand pair can overflow.
FloatVal fArith(Op op, const FloatVal& a, const FloatVal& b, bool single, bool& overflow, bool& mkNan, bool& divZero);
FloatVal fNeg(const FloatVal& a);
FloatVal fRound(const FloatVal& a, bool single);
FloatVal fFromInt(const IntVal& a, bool single);
int fCmp(Op op, const FloatVal& a, const FloatVal& b);
void fAssume(Op op, FloatVal& a, FloatVal& b);

}  // namespace ws
