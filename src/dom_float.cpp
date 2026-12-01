#include <cfloat>
#include <cmath>
#include "dom_int.hpp"

namespace ws {

static double dn(double x) { return std::isinf(x) ? x : std::nextafter(x, -INFINITY); }
static double up(double x) { return std::isinf(x) ? x : std::nextafter(x, INFINITY); }

FloatVal FloatVal::top(bool n) { return range(-INFINITY, INFINITY, n); }
bool FloatVal::contains(double d) const { return std::isnan(d) ? nan : lo <= d && d <= hi; }
FloatVal FloatVal::join(const FloatVal& b) const {
  if (empty()) { FloatVal r = b; r.nan |= nan; return r; }
  if (b.empty()) { FloatVal r = *this; r.nan |= b.nan; return r; }
  return range(std::fmin(lo, b.lo), std::fmax(hi, b.hi), nan || b.nan);
}
FloatVal FloatVal::meet(const FloatVal& b) const {
  FloatVal r;
  if (!empty() && !b.empty()) r = range(std::fmax(lo, b.lo), std::fmin(hi, b.hi));
  r.nan = nan && b.nan;
  if (r.empty()) { r.lo = 1; r.hi = -1; }
  return r;
}
FloatVal FloatVal::widen(const FloatVal& b) const {
  if (empty() || b.empty()) return join(b);
  static const double th[] = {0, 1, 10, 100, 1000, 1e4, 1e6, 1e9, 1e12, 1e18, 1e30, 1e38, 1e100, 1e300, INFINITY};
  FloatVal r = range(lo, hi, nan || b.nan);
  if (b.lo < lo) { r.lo = -INFINITY; for (double t : th) if (-t <= b.lo) { r.lo = -t; break; } if (b.lo >= 0) r.lo = 0; }
  if (b.hi > hi) { r.hi = INFINITY; for (double t : th) if (t >= b.hi) { r.hi = t; break; } if (b.hi <= 0) r.hi = 0; }
  return r;
}
std::string FloatVal::str() const {
  std::string s = empty() ? "" : "[" + fmtDouble(lo) + ", " + fmtDouble(hi) + "]";
  if (nan) s += s.empty() ? "NaN" : " or NaN";
  return s.empty() ? "empty" : s;
}

// Outward by one unit of the target format, unless the value is exact there.
FloatVal fRound(const FloatVal& a, bool single) {
  if (!single || a.empty()) return a;
  FloatVal r = a;
  float l = (float)a.lo, h = (float)a.hi;
  if ((double)l > a.lo) l = std::nextafterf(l, -INFINITY);
  if ((double)h < a.hi) h = std::nextafterf(h, INFINITY);
  r.lo = l;
  r.hi = h;
  return r;
}

FloatVal fNeg(const FloatVal& a) {
  if (a.empty()) return a;
  return FloatVal::range(-a.hi, -a.lo, a.nan);
}

FloatVal fArith(Op op, const FloatVal& a, const FloatVal& b, bool single, bool& overflow, bool& mkNan, bool& divZero) {
  overflow = mkNan = divZero = false;
  FloatVal r;
  r.nan = (a.nan && !b.isBot()) || (b.nan && !a.isBot());
  if (a.empty() || b.empty()) return r;
  bool aInf = std::isinf(a.lo) || std::isinf(a.hi), bInf = std::isinf(b.lo) || std::isinf(b.hi);
  auto has0 = [](const FloatVal& f) { return f.lo <= 0 && f.hi >= 0; };
  double c[8];
  int n = 0;
  auto put = [&](double v) { if (!std::isnan(v)) c[n++] = v; };
  switch (op) {
    case Op::Add: put(a.lo + b.lo); put(a.hi + b.hi); mkNan = (a.hi == INFINITY && b.lo == -INFINITY) || (a.lo == -INFINITY && b.hi == INFINITY); break;
    case Op::Sub: put(a.lo - b.hi); put(a.hi - b.lo); mkNan = (a.hi == INFINITY && b.hi == INFINITY) || (a.lo == -INFINITY && b.lo == -INFINITY); break;
    case Op::Mul:
      put(a.lo * b.lo); put(a.lo * b.hi); put(a.hi * b.lo); put(a.hi * b.hi);
      mkNan = (aInf && has0(b)) || (bInf && has0(a));
      if (mkNan) { put(0); }
      break;
    default:
      if (has0(b)) {
        divZero = !(a.lo == 0 && a.hi == 0);
        mkNan = has0(a) || (aInf && bInf);
        r = FloatVal::range(-INFINITY, INFINITY, r.nan);
        overflow = true;
        if (mkNan) r.nan = true;
        return r;
      }
      put(a.lo / b.lo); put(a.lo / b.hi); put(a.hi / b.lo); put(a.hi / b.hi);
      mkNan = aInf && bInf;
      if (mkNan || bInf) put(0);
  }
  if (mkNan) r.nan = true;
  if (n == 0 || mkNan) { r.lo = -INFINITY; r.hi = INFINITY; overflow = true; return r; }
  double lo = c[0], hi = c[0];
  for (int i = 1; i < n; i++) { lo = std::fmin(lo, c[i]); hi = std::fmax(hi, c[i]); }
  r.lo = dn(lo);
  r.hi = up(hi);
  // Exact cases keep their bounds: integers of moderate size under + - *.
  auto tidy = [](const FloatVal& f) { return std::fabs(f.lo) < 1e7 && std::fabs(f.hi) < 1e7 && f.lo == std::trunc(f.lo) && f.hi == std::trunc(f.hi); };
  if (op != Op::Div && tidy(a) && tidy(b) && std::fabs(lo) < (single ? 16777216.0 : 9007199254740992.0) && std::fabs(hi) < (single ? 16777216.0 : 9007199254740992.0)) { r.lo = lo; r.hi = hi; }
  bool keepL = r.lo == lo, keepH = r.hi == hi;
  if (single) {
    FloatVal q = fRound(r, true);
    if (!keepL || !keepH) { q.lo = std::nextafterf((float)q.lo, -INFINITY); q.hi = std::nextafterf((float)q.hi, INFINITY); }
    r.lo = q.lo;
    r.hi = q.hi;
  }
  // nextafter above the largest finite number gives infinity, so this over-reports slightly.
  overflow = (std::isinf(r.lo) || std::isinf(r.hi));
  if (a.lo >= 0 && b.lo >= 0 && op != Op::Sub && r.lo < 0) r.lo = 0;
  return r;
}

FloatVal fFromInt(const IntVal& a, bool single) {
  if (a.isBot()) return {};
  auto lowd = [&](i128 v) { double d = (double)v; if (single) { float f = (float)v; d = f; } return (i128)d > v ? (single ? (double)std::nextafterf((float)d, -INFINITY) : dn(d)) : d; };
  auto hid = [&](i128 v) { double d = (double)v; if (single) { float f = (float)v; d = f; } return (i128)d < v ? (single ? (double)std::nextafterf((float)d, INFINITY) : up(d)) : d; };
  return FloatVal::range(lowd(a.lo), hid(a.hi));
}

int fCmp(Op op, const FloatVal& a, const FloatVal& b) {
  bool n = a.nan || b.nan, e = a.empty() || b.empty();
  if (e) return n ? (op == Op::Ne ? 1 : 0) : -1;
  int r = -1;
  switch (op) {
    case Op::Lt: r = a.hi < b.lo ? 1 : a.lo >= b.hi ? 0 : -1; break;
    case Op::Le: r = a.hi <= b.lo ? 1 : a.lo > b.hi ? 0 : -1; break;
    case Op::Gt: r = b.hi < a.lo ? 1 : b.lo >= a.hi ? 0 : -1; break;
    case Op::Ge: r = b.hi <= a.lo ? 1 : b.lo > a.hi ? 0 : -1; break;
    case Op::Eq: r = a.lo == a.hi && b.lo == b.hi && a.lo == b.lo ? 1 : (a.hi < b.lo || b.hi < a.lo) ? 0 : -1; break;
    case Op::Ne: r = a.lo == a.hi && b.lo == b.hi && a.lo == b.lo ? 0 : (a.hi < b.lo || b.hi < a.lo) ? 1 : -1; break;
    default: break;
  }
  if (n && r == (op == Op::Ne ? 0 : 1)) r = -1;
  return r;
}

void fAssume(Op op, FloatVal& a, FloatVal& b) {
  // Callers pass operators that are false for NaN, except Ne, which keeps NaN.
  if (op == Op::Ne) return;
  a.nan = b.nan = false;
  if (a.empty() || b.empty()) { a = b = FloatVal{}; return; }
  switch (op) {
    case Op::Lt: case Op::Le: a.hi = std::fmin(a.hi, b.hi); b.lo = std::fmax(a.lo, b.lo); break;
    case Op::Gt: case Op::Ge: a.lo = std::fmax(a.lo, b.lo); b.hi = std::fmin(a.hi, b.hi); break;
    case Op::Eq: a = b = a.meet(b); break;
    default: break;
  }
  if (a.empty() || b.empty()) a = b = FloatVal{};
}

}  // namespace ws
