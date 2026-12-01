#include "dom_int.hpp"

#include <algorithm>

namespace ws {

int plantedBug = 0;
bool plainIntervals = false;

namespace {
const i128 LOW = -((i128)1 << 63), HIGH = ((i128)1 << 64) - 1;
const i128 HUGE_ = (i128)1 << 100;

i128 gcd(i128 a, i128 b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b) { i128 t = a % b; a = b; b = t; }
  return a;
}
i128 fmodp(i128 a, i128 m) { i128 q = a % m; return q < 0 ? q + m : q; }
i128 sat(i128 v) { return v > HUGE_ ? HUGE_ : v < -HUGE_ ? -HUGE_ : v; }
i128 mulSat(i128 a, i128 b) {
  i128 r;
  if (__builtin_mul_overflow(a, b, &r)) return (a < 0) != (b < 0) ? -HUGE_ : HUGE_;
  return sat(r);
}
int topBit(u64 v) { return v ? 63 - __builtin_clzll(v) : -1; }
u64 lowMask(int n) { return n >= 64 ? ~0ull : n <= 0 ? 0 : ((1ull << n) - 1); }
int ctz128(i128 v) {
  if (v == 0) return 127;
  int n = 0;
  while (!(v & 1)) { v >>= 1; n++; }
  return n;
}
IntVal raw(i128 lo, i128 hi, i128 m, i128 r, u64 z, u64 o) {
  IntVal v;
  v.lo = lo; v.hi = hi; v.m = m; v.r = r; v.z = z; v.o = o;
  v.reduce();
  return v;
}
// Bit facts of a 64-bit pattern are meaningful for a value only inside this window.
bool windowed(const IntVal& a) { return a.lo >= LOW && a.hi <= HIGH; }
}  // namespace

IntVal IntVal::range(i128 l, i128 h) {
  IntVal v;
  v.lo = l; v.hi = h;
  if (l > h) return bot();
  v.reduce();
  return v;
}

bool IntVal::contains(i128 v) const {
  if (v < lo || v > hi) return false;
  if (m == 0 ? v != r : fmodp(v - r, m) != 0) return false;
  u64 p = (u64)v;
  return (p & z) == 0 && (p & o) == o;
}

void IntVal::reduce() {
  if (plainIntervals) {
    if (m == 0 && (r < lo || r > hi)) { *this = IntVal(); return; }
    if (m == 0) lo = hi = r;
    z = o = 0;
    m = lo == hi ? 0 : 1;
    r = lo == hi ? lo : 0;
    if (lo > hi) *this = IntVal();
    return;
  }
  for (int it = 0; it < 3; it++) {
    if (lo > hi || (z & o)) { *this = IntVal(); return; }
    IntVal before = *this;
    // congruence and interval
    if (m > 1) {
      r = fmodp(r, m);
      lo += fmodp(r - lo, m);
      hi -= fmodp(hi - r, m);
      if (lo > hi) { *this = IntVal(); return; }
    } else if (m == 0) {
      if (r < lo || r > hi) { *this = IntVal(); return; }
      lo = hi = r;
    }
    if (lo == hi) {
      m = 0; r = lo;
      if (lo >= LOW && lo <= HIGH) {
        u64 p = (u64)lo;
        if ((p & z) || (p & o) != o) { *this = IntVal(); return; }
        o = p; z = ~p;
      } else z = o = 0;
      return;
    }
    if (!(lo >= LOW && hi <= HIGH)) { z = o = 0; return; }
    // interval to bits: the shared prefix of both ends
    if ((lo >= 0) == (hi >= 0)) {
      u64 a = (u64)lo, b = (u64)hi;
      int t = topBit(a ^ b);
      u64 pre = ~lowMask(t + 1);
      o |= a & pre;
      z |= ~a & pre;
    }
    // congruence to low bits
    if (m > 1) {
      int k = std::min(ctz128(m), 63);
      u64 mk = lowMask(k);
      o |= (u64)r & mk;
      z |= ~(u64)r & mk;
    }
    if (z & o) { *this = IntVal(); return; }
    // bits to interval
    if (lo >= 0) {
      lo = std::max(lo, (i128)o);
      hi = std::min(hi, (i128)(u64)~z);
    } else if (hi <= ((i128)1 << 63) - 1) {
      const u64 S = 1ull << 63;
      u64 mn = o, mx = ~z;
      if (!(z & S)) mn |= S;
      if (!(o & S)) mx &= ~S;
      lo = std::max(lo, (i128)(i64)mn);
      hi = std::min(hi, (i128)(i64)mx);
    }
    // low bits to congruence
    u64 known = z | o;
    int k = ~known ? __builtin_ctzll(~known) : 64;
    if (k > 62) k = 62;
    if (k > 0 && m != 0 && ctz128(m) < k) {
      // combine x = r (mod m) with x = o (mod 2^k)
      i128 g = (i128)1 << ctz128(m), m2 = (i128)1 << k, r2 = (i128)(o & lowMask(k));
      if (m == 1) { m = m2; r = r2; }
      else if (fmodp(r - r2, g) != 0) { *this = IntVal(); return; }
      else if (m < ((i128)1 << 40)) {
        i128 step = m, x = r;
        int guard = 0;
        // m = g * odd; advance until the low bits agree
        while (fmodp(x - r2, m2) != 0 && guard++ < 4096) x += step;
        if (fmodp(x - r2, m2) == 0) { m = m / g * m2; r = fmodp(x, m); }
      }
    }
    if (*this == before) return;
  }
  if (lo > hi) *this = IntVal();
}

bool IntVal::leq(const IntVal& b) const {
  if (isBot()) return true;
  if (b.isBot()) return false;
  if (lo < b.lo || hi > b.hi) return false;
  if (b.m == 0) { if (!(lo == hi && lo == b.r)) return false; }
  else if (b.m > 1) {
    if (fmodp(r - b.r, b.m) != 0 || (m != 0 && fmodp(m, b.m) != 0)) return false;
  }
  if (!windowed(b)) return true;
  return (b.z & ~z) == 0 && (b.o & ~o) == 0;
}

IntVal IntVal::join(const IntVal& b) const {
  if (isBot()) return b;
  if (b.isBot()) return *this;
  i128 g = gcd(gcd(m, b.m), r - b.r);
  return raw(std::min(lo, b.lo), std::max(hi, b.hi), g, g ? fmodp(r, g) : r, z & b.z, o & b.o);
}

IntVal IntVal::meet(const IntVal& b) const {
  if (isBot() || b.isBot()) return bot();
  i128 nl = std::max(lo, b.lo), nh = std::min(hi, b.hi);
  if (nl > nh) return bot();
  i128 nm = m, nr = r;
  if (m == 0) { if (!b.contains(r)) return bot(); }
  else if (b.m == 0) { if (!contains(b.r)) return bot(); nm = 0; nr = b.r; }
  else {
    i128 g = gcd(m, b.m);
    if (fmodp(r - b.r, g) != 0) return bot();
    if (b.m > m) { nm = b.m; nr = b.r; }
    const i128 sm = m > b.m ? b.m : m, sr = m > b.m ? b.r : r;
    if (sm / g <= 4096 && nm < ((i128)1 << 50) && sm / g > 1) {
      i128 x = nr;
      while (fmodp(x - sr, sm) != 0) x += nm;
      nm = nm / g * sm;
      nr = fmodp(x, nm);
    }
  }
  return raw(nl, nh, nm, nr, z | b.z, o | b.o);
}

IntVal IntVal::widen(const IntVal& b, const std::vector<i128>& thr) const {
  if (isBot()) return b;
  if (b.isBot()) return *this;
  IntVal j = join(b);
  if (j.lo < lo) {
    i128 t = LOW;
    for (i128 x : thr) if (x <= j.lo) t = std::max(t, x);
    j.lo = std::min(j.lo, t);
  }
  if (j.hi > hi) {
    i128 t = HIGH;
    for (i128 x : thr) if (x >= j.hi) t = std::min(t, x);
    j.hi = std::max(j.hi, t);
  }
  // The other components only lose information here, so their chains are finite.
  j.reduce();
  return j;
}

std::string IntVal::str() const {
  if (isBot()) return "empty";
  if (lo == hi) return str128(lo);
  std::string s = "[" + str128(lo) + ", " + str128(hi) + "]";
  if (m > 1) s += " = " + str128(r) + " mod " + str128(m);
  return s;
}

IntVal iAdd(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  i128 g = gcd(a.m, b.m);
  i128 r = a.r + b.r;
  if (plantedBug == 1 && a.hi < HUGE_) return raw(a.lo + b.lo, std::max(a.lo + b.lo, a.hi + b.hi - 1), 1, 0, 0, 0);
  return raw(a.lo + b.lo, a.hi + b.hi, g, g ? fmodp(r, g) : r, 0, 0);
}
IntVal iNeg(const IntVal& a) {
  if (a.isBot()) return a;
  return raw(-a.hi, -a.lo, a.m, a.m ? fmodp(-a.r, a.m) : -a.r, 0, 0);
}
IntVal iSub(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  i128 g = gcd(a.m, b.m), r = a.r - b.r;
  return raw(a.lo - b.hi, a.hi - b.lo, g, g ? fmodp(r, g) : r, 0, 0);
}
IntVal iNot(const IntVal& a) {
  if (a.isBot()) return a;
  IntVal v = raw(-a.hi - 1, -a.lo - 1, a.m, a.m ? fmodp(-a.r - 1, a.m) : -a.r - 1, 0, 0);
  if (windowed(a) && windowed(v)) { v.z |= a.o; v.o |= a.z; v.reduce(); }
  return v;
}
IntVal iMul(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  i128 p[4] = {mulSat(a.lo, b.lo), mulSat(a.lo, b.hi), mulSat(a.hi, b.lo), mulSat(a.hi, b.hi)};
  i128 m = 1, r = 0;
  const i128 L = (i128)1 << 60;
  auto small = [&](i128 x) { return x < L && x > -L; };
  if (small(a.m) && small(b.m) && small(a.r) && small(b.r)) {
    m = gcd(gcd(a.m * b.m, a.m * b.r), b.m * a.r);
    r = a.r * b.r;
    if (m) r = fmodp(r, m);
  }
  // Saturated corners stand for anything larger, so they must not act as exact bounds.
  const i128 CAP = (i128)1 << 70;
  i128 lo = std::min(*std::min_element(p, p + 4), CAP), hi = std::max(*std::max_element(p, p + 4), -CAP);
  if (lo == CAP || hi == -CAP) { m = 1; r = 0; }
  return raw(lo, hi, m, r, 0, 0);
}
IntVal iDiv(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  IntVal res = IntVal::bot();
  auto part = [&](i128 bl, i128 bh) {
    if (bl > bh) return;
    i128 p[4] = {a.lo / bl, a.lo / bh, a.hi / bl, a.hi / bh};
    res = res.join(IntVal::range(*std::min_element(p, p + 4), *std::max_element(p, p + 4)));
  };
  part(b.lo, std::min<i128>(b.hi, -1));
  part(std::max<i128>(b.lo, 1), b.hi);
  return res;
}
IntVal iMod(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  i128 M = std::max(b.hi, -b.lo);  // |divisor| <= M
  if (M <= 0) return IntVal::bot();
  i128 mn = b.lo > 0 ? b.lo : b.hi < 0 ? -b.hi : 1;
  if (a.lo > -mn && a.hi < mn) return a;
  IntVal v = IntVal::range(a.lo < 0 ? std::max(a.lo, -(M - 1)) : 0, a.hi > 0 ? std::min(a.hi, M - 1) : 0);
  if (b.isCst()) {
    i128 g = gcd(a.m, b.lo);
    if (g > 1) v = v.meet(raw(-HUGE_, HUGE_, g, fmodp(a.r, g), 0, 0));
  }
  return v;
}
IntVal iShl(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  int bl = (int)std::max<i128>(b.lo, 0), bh = (int)std::min<i128>(b.hi, 63);
  if (bl > bh) return IntVal::bot();
  IntVal v = iMul(a, IntVal::range((i128)1 << bl, (i128)1 << bh));
  if (bl == bh) v = iMul(a, IntVal::cst((i128)1 << bl));
  else if (windowed(v) && bl) { v.z |= lowMask(bl); v.reduce(); }
  return v;
}
IntVal iShr(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  int bl = (int)std::max<i128>(b.lo, 0), bh = (int)std::min<i128>(b.hi, 63);
  if (bl > bh) return IntVal::bot();
  i128 p[4] = {a.lo >> bl, a.lo >> bh, a.hi >> bl, a.hi >> bh};
  IntVal v = IntVal::range(*std::min_element(p, p + 4), *std::max_element(p, p + 4));
  if (bl == bh && windowed(a) && !v.isBot()) {
    u64 hiM = ~lowMask(64 - bl);
    if (a.lo >= 0) { v.z |= (a.z >> bl) | hiM; v.o |= a.o >> bl; v.reduce(); }
    else if (a.hi < ((i128)1 << 63)) { v.z |= (u64)((i64)a.z >> bl); v.o |= (u64)((i64)a.o >> bl); v.reduce(); }
  }
  return v;
}

namespace {
// Range of a value whose pattern has these known bits; sgn says how to read bit 63.
IntVal fromBits(u64 z, u64 o, bool nonNeg) {
  IntVal v;
  if (nonNeg) { v.lo = 0; v.hi = HIGH; } else { v.lo = LOW; v.hi = ((i128)1 << 63) - 1; }
  v.z = z; v.o = o;
  v.reduce();
  return v;
}
IntVal bitOp(const IntVal& a, const IntVal& b, u64 z, u64 o) {
  // Operands of a C bitwise operator share one type: both signed-range or both unsigned-range.
  if (a.lo >= 0 && b.lo >= 0) return fromBits(z, o, true);
  if (a.hi < ((i128)1 << 63) && b.hi < ((i128)1 << 63)) return fromBits(z, o, false);
  return IntVal::range(LOW, HIGH);
}
}  // namespace

IntVal iAnd(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  IntVal v = bitOp(a, b, a.z | b.z, a.o & b.o);
  if (a.lo >= 0) v = v.meet(IntVal::range(0, a.hi));
  if (b.lo >= 0) v = v.meet(IntVal::range(0, b.hi));
  if (plantedBug == 2 && !v.isBot()) return v.meet(IntVal::range(v.lo, std::max(v.lo, v.hi / 2)));
  return v;
}
IntVal iOr(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  IntVal v = bitOp(a, b, a.z & b.z, a.o | b.o);
  if (a.lo >= 0 && b.lo >= 0) {
    int t = std::max(topBit((u64)a.hi), topBit((u64)b.hi));
    v = v.meet(IntVal::range(std::max(a.lo, b.lo), (i128)lowMask(t + 1)));
  }
  return v;
}
IntVal iXor(const IntVal& a, const IntVal& b) {
  if (a.isBot() || b.isBot()) return IntVal::bot();
  IntVal v = bitOp(a, b, (a.z & b.z) | (a.o & b.o), (a.o & b.z) | (a.z & b.o));
  if (a.lo >= 0 && b.lo >= 0) {
    int t = std::max(topBit((u64)a.hi), topBit((u64)b.hi));
    v = v.meet(IntVal::range(0, (i128)lowMask(t + 1)));
  }
  return v;
}

bool iFits(const IntVal& a, const Type* t) { return a.isBot() || (a.lo >= t->minVal() && a.hi <= t->maxVal()); }

IntVal iWrap(const IntVal& a, const Type* t) {
  if (a.isBot()) return a;
  if (t->k == TK::Bool) {
    if (!a.contains(0)) return IntVal::cst(1);
    return a.isCst() ? IntVal::cst(0) : IntVal::range(0, 1);
  }
  if (iFits(a, t)) return a;
  int w = (int)t->size * 8;
  i128 M = (i128)1 << w;
  if (plantedBug == 3) return a.meet(IntVal::ofType(t)).isBot() ? IntVal::ofType(t) : a.meet(IntVal::ofType(t));
  if (a.hi - a.lo < M) {
    i128 k = fmodp(a.lo - t->minVal(), M) - (a.lo - t->minVal());  // multiple of M
    if (a.hi + k <= t->maxVal()) return raw(a.lo + k, a.hi + k, a.m, a.r + k, 0, 0);
  }
  IntVal v = IntVal::ofType(t);
  i128 g = gcd(a.m, M);
  u64 lm = lowMask(w), z = 0, o = 0;
  if (windowed(a)) {
    z = a.z & lm;
    o = a.o & lm;
    u64 s = 1ull << (w - 1);
    if (!t->sgn || (z & s)) z |= ~lm;
    else if (o & s) o |= ~lm;
  }
  return raw(v.lo, v.hi, g ? g : 1, g ? fmodp(a.r, g) : 0, z, o);
}

int iCmp(Op op, const IntVal& a, const IntVal& b) {
  switch (op) {
    case Op::Lt: return a.hi < b.lo ? 1 : a.lo >= b.hi ? 0 : -1;
    case Op::Le: return a.hi <= b.lo ? 1 : a.lo > b.hi ? 0 : -1;
    case Op::Gt: return iCmp(Op::Lt, b, a);
    case Op::Ge: return iCmp(Op::Le, b, a);
    case Op::Eq: return a.isCst() && b.isCst() && a.lo == b.lo ? 1 : a.meet(b).isBot() ? 0 : -1;
    case Op::Ne: { int c = iCmp(Op::Eq, a, b); return c < 0 ? -1 : !c; }
    default: return -1;
  }
}

void iAssume(Op op, IntVal& a, IntVal& b) {
  switch (op) {
    case Op::Lt: { IntVal x = a.meet(IntVal::range(-HUGE_, b.hi - 1)), y = b.meet(IntVal::range(a.lo + 1, HUGE_)); a = x; b = y; break; }
    case Op::Le: { IntVal x = a.meet(IntVal::range(-HUGE_, plantedBug == 4 ? b.hi - 1 : b.hi)), y = b.meet(IntVal::range(a.lo, HUGE_)); a = x; b = y; break; }
    case Op::Gt: iAssume(Op::Lt, b, a); break;
    case Op::Ge: iAssume(Op::Le, b, a); break;
    case Op::Eq: a = b = a.meet(b); break;
    case Op::Ne: {
      auto cut = [](const IntVal& x, i128 v) {
        IntVal q = x;
        if (q.lo == v && q.hi == v) return IntVal::bot();
        if (q.lo == v) q.lo++;
        else if (q.hi == v) q.hi--;
        q.reduce();
        return q;
      };
      IntVal x = b.isCst() ? cut(a, b.lo) : a, y = a.isCst() ? cut(b, a.lo) : b;
      a = x; b = y;
      break;
    }
    default: break;
  }
  if (a.isBot() || b.isBot()) a = b = IntVal::bot();
}

Op negOp(Op op) {
  switch (op) {
    case Op::Lt: return Op::Ge; case Op::Le: return Op::Gt; case Op::Gt: return Op::Le;
    case Op::Ge: return Op::Lt; case Op::Eq: return Op::Ne; default: return Op::Eq;
  }
}
Op swapOp(Op op) {
  switch (op) {
    case Op::Lt: return Op::Gt; case Op::Le: return Op::Ge; case Op::Gt: return Op::Lt; case Op::Ge: return Op::Le; default: return op;
  }
}

}  // namespace ws
