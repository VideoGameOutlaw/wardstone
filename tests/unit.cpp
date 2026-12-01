// Brute-force checks of the abstract transfer functions, and case dumps for the oracles.
#include <cmath>
#include <cstdio>
#include <cstring>
#include "../src/dom_int.hpp"
#include "../src/fuzzgen.hpp"
#include "../src/octagon.hpp"
#include "../src/polyhedra.hpp"

using namespace ws;

static size_t cases = 0, fails = 0;
static void expect(bool ok, const char* what) {
  cases++;
  if (!ok && fails++ < 20) printf("FAILED: %s\n", what);
}

static Type mkType(int bytes, bool sgn) { Type t; t.k = TK::Int; t.size = bytes; t.sgn = sgn; return t; }

// Every abstraction of a set of 4-bit values: interval, congruence and bit mask.
static std::vector<IntVal> small(bool sgn) {
  std::vector<IntVal> v;
  int lo = sgn ? -8 : 0, hi = sgn ? 7 : 15;
  for (int a = lo; a <= hi; a++) for (int b = a; b <= hi; b++) v.push_back(IntVal::range(a, b));
  for (int m = 2; m <= 4; m++) for (int r = 0; r < m; r++) { IntVal x; x.lo = lo; x.hi = hi; x.m = m; x.r = r; x.reduce(); v.push_back(x); }
  for (int z = 0; z < 8; z++) for (int o = 0; o < 8; o++) if (!(z & o)) { IntVal x; x.lo = lo; x.hi = hi; x.z = (u64)z; x.o = (u64)o; x.reduce(); if (!x.isBot()) v.push_back(x); }
  return v;
}

static void transfer() {
  for (int sg = 0; sg < 2; sg++) {
    auto vs = small(sg);
    int lo = sg ? -8 : 0, hi = sg ? 7 : 15;
    Type t8 = mkType(1, sg);
    for (size_t i = 0; i < vs.size(); i++) {
      const IntVal& a = vs[i];
      for (int x = lo; x <= hi; x++) if (a.contains(x)) {
        expect(iNeg(a).contains(-x), "negation");
        expect(iNot(a).contains(~x), "complement");
        for (int k = 0; k < 2; k++) for (int b = 1; b <= 8; b *= 2) { Type t = mkType(b, k); i128 w = x, M = pow2(b * 8); w = ((w % M) + M) % M; if (k && w > t.maxVal()) w -= M; expect(iWrap(a, &t).contains(w), "wrap"); }
      }
      for (size_t j = 0; j < vs.size(); j += 1 + (i % 3)) {
        const IntVal& b = vs[j];
        IntVal add = iAdd(a, b), sub = iSub(a, b), mul = iMul(a, b), dv = iDiv(a, b), md = iMod(a, b), an = iAnd(a, b), orv = iOr(a, b), xo = iXor(a, b), jn = a.join(b), mt = a.meet(b), sl = iShl(a, b), sr = iShr(a, b);
        IntVal wd = a.widen(b, {-8, 0, 8});
        expect(a.leq(jn) && b.leq(jn), "join is an upper bound");
        expect(a.leq(wd) && b.leq(wd), "widening is an upper bound");
        IntVal pa[6], pb[6];
        static const Op ops[] = {Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne};
        int cm[6];
        for (int q = 0; q < 6; q++) { pa[q] = a; pb[q] = b; iAssume(ops[q], pa[q], pb[q]); cm[q] = iCmp(ops[q], a, b); }
        for (int x = lo; x <= hi; x++) {
          bool ax = a.contains(x);
          if (ax) expect(jn.contains(x), "join");
          if (ax && b.contains(x)) expect(mt.contains(x), "meet");
          if (!ax) continue;
          for (int y = lo; y <= hi; y++) {
            if (!b.contains(y)) continue;
            expect(add.contains(x + y), "addition");
            expect(sub.contains(x - y), "subtraction");
            expect(mul.contains(x * y), "multiplication");
            if (y) { expect(dv.contains(x / y), "division"); expect(md.contains(x % y), "remainder"); }
            expect(an.contains(x & y), "and");
            expect(orv.contains(x | y), "or");
            expect(xo.contains(x ^ y), "xor");
            if (y >= 0) { expect(sl.contains((i128)x * (1 << y)), "left shift"); expect(sr.contains(x >> y), "right shift"); }
            bool truth[6] = {x < y, x <= y, x > y, x >= y, x == y, x != y};
            for (int q = 0; q < 6; q++) {
              if (truth[q]) expect(pa[q].contains(x) && pb[q].contains(y), "guard");
              expect(cm[q] < 0 || cm[q] == truth[q], "comparison");
            }
          }
        }
      }
    }
  }
}

static void leqMatchesSets() {
  auto vs = small(true);
  for (auto& a : vs) for (auto& b : vs) if (a.leq(b)) {
    bool sub = true;
    for (int x = -8; x <= 7; x++) if (a.contains(x) && !b.contains(x)) sub = false;
    expect(sub, "inclusion");
  }
}

static void floats() {
  Rng r(5);
  auto rnd = [&]() -> double {
    switch (r.below(6)) {
      case 0: return 0;
      case 1: return r.below(20) - 10;
      case 2: return (r.below(2000) - 1000) / 7.0;
      case 3: return ldexp(r.below(1000) + 1, r.below(400) - 200) * (r.chance(50) ? 1 : -1);
      case 4: return r.chance(50) ? 1e308 : -1e308;
      default: { u64 b = r.next(); double d; memcpy(&d, &b, 8); return std::isnan(d) ? 1.0 : d; }
    }
  };
  static const Op ops[] = {Op::Add, Op::Sub, Op::Mul, Op::Div};
  for (int k = 0; k < 60000; k++) {
    bool single = r.chance(30);
    auto c = [&](double d) { return single ? (double)(float)d : d; };
    double a = c(rnd()), b = c(rnd()), p = c(rnd()), q = c(rnd());
    FloatVal x = FloatVal::range(std::fmin(a, b), std::fmax(a, b)), y = FloatVal::range(std::fmin(p, q), std::fmax(p, q));
    for (Op op : ops) {
      bool ov, nn, dz;
      FloatVal z = fArith(op, x, y, single, ov, nn, dz);
      for (double u : {a, b}) for (double v : {p, q}) {
        double w = op == Op::Add ? u + v : op == Op::Sub ? u - v : op == Op::Mul ? u * v : u / v;
        w = c(w);
        expect(z.contains(w), "floating-point operation");
        if (std::isnan(w)) expect(nn, "NaN is reported");
        if (std::isinf(w) && std::isfinite(u) && std::isfinite(v)) expect(op == Op::Div && v == 0 ? dz : ov, "overflow is reported");
      }
    }
    for (double u : {a, b}) expect(fRound(x, true).contains((double)(float)u), "rounding to float");
    i64 n1 = (i64)r.next(), n2 = n1 + r.below(1000);
    if (n2 >= n1) { FloatVal f = fFromInt(IntVal::range(n1, n2), single); expect(f.contains(single ? (double)(float)n1 : (double)n1) && f.contains(single ? (double)(float)n2 : (double)n2), "integer to float"); }
  }
}

// Incremental closure must give the same matrix as full closure.
static void octagons() {
  Rng r(9);
  for (int k = 0; k < 3000; k++) {
    int n = 2 + r.below(4);
    Octagon inc(n), full(n);
    int m = 1 + r.below(8);
    for (int q = 0; q < m; q++) {
      int x = r.below(n), y = r.below(n), a = r.chance(50) ? 1 : -1, b = r.chance(50) ? 1 : -1;
      if (x == y) b = 0;
      i64 c = r.below(20) - 6;
      inc.add(x, a, b ? y : 0, b, c);
      int i = a > 0 ? 2 * x : 2 * x + 1, j = b == 0 ? (i ^ 1) : b > 0 ? 2 * y + 1 : 2 * y;
      i64 w = b == 0 ? 2 * c : c;
      if (w < full.at(i, j)) { full.at(i, j) = w; full.at(j ^ 1, i ^ 1) = w; }
    }
    full.close();
    expect(inc.bottom == full.bottom, "incremental emptiness");
    if (!inc.bottom) expect(inc.m == full.m, "incremental closure");
  }
}

static std::string row(const Row& r) { std::string s = "["; for (size_t i = 0; i < r.size(); i++) s += (i ? "," : "") + str128(r[i]); return s + "]"; }
static std::string rows(const std::vector<Row>& v) { std::string s = "["; for (size_t i = 0; i < v.size(); i++) s += (i ? "," : "") + row(v[i]); return s + "]"; }

// Cases for tests/oracle.py, one JSON object per line.
static void dump(int count) {
  Rng r(11);
  for (int k = 0; k < count; k++) {
    int n = 2 + r.below(2);
    Octagon o(n);
    std::string cs;
    int m = 2 + r.below(5);
    auto addC = [&](int x, int a, int y, int b, int c) { o.add(x, a, y, b, c); cs += (cs.empty() ? "" : ",") + std::string("[") + std::to_string(x) + "," + std::to_string(a) + "," + std::to_string(y) + "," + std::to_string(b) + "," + std::to_string(c) + "]"; };
    for (int x = 0; x < n; x++) { addC(x, 1, 0, 0, 4); addC(x, -1, 0, 0, 4); }
    for (int q = 0; q < m; q++) { int x = r.below(n), y = (x + 1 + r.below(n - 1)) % n; addC(x, r.chance(50) ? 1 : -1, y, r.chance(50) ? 1 : -1, r.below(9) - 3); }
    std::string op;
    Octagon p = o;
    int kind = r.below(3), x = r.below(n), y = (x + 1) % n, c = r.below(5) - 2;
    if (kind == 0) { p.forget(x); p.setRange(x, -4, 4); }
    else if (kind == 1) p.assignShift(x, c, c + 1);
    else p.assignVar(x, r.chance(50) ? 1 : -1, y, c);
    std::string mat, mat2;
    for (i64 v : o.m) mat += (mat.empty() ? "" : ",") + (v == Octagon::INF ? std::string("null") : std::to_string(v));
    for (i64 v : p.m) mat2 += (mat2.empty() ? "" : ",") + (v == Octagon::INF ? std::string("null") : std::to_string(v));
    (void)op;
    int sign = kind == 2 ? (p.bottom ? 0 : (p.bound(x, 1, y, -1) == c && p.bound(x, -1, y, 1) == -c) ? 1 : -1) : 0;
    printf("{\"t\":\"oct\",\"n\":%d,\"cons\":[%s],\"empty\":%s,\"m\":[%s],\"kind\":%d,\"x\":%d,\"y\":%d,\"c\":%d,\"sign\":%d,\"m2\":[%s],\"empty2\":%s}\n", n, cs.c_str(), o.bottom ? "true" : "false", mat.c_str(), kind, x, y, c, sign, mat2.c_str(), p.bottom ? "true" : "false");
  }
  for (int k = 0; k < count; k++) {
    int d = 2 + r.below(2);
    auto rnd = [&](std::vector<Row>& cs) {
      Poly p(d);
      for (int x = 0; x < d && r.chance(85); x++) for (int s = -1; s <= 1; s += 2) { Row q((size_t)d + 1, 0); q[0] = r.below(6) + 1; q[(size_t)x + 1] = s; cs.push_back(q); }
      for (int q = 0; q < 1 + r.below(4); q++) { Row w((size_t)d + 1); for (auto& z : w) z = r.below(7) - 3; w[0] = r.below(9) - 2; cs.push_back(w); }
      for (auto& c : cs) p.addConstraint(c, false);
      return p;
    };
    std::vector<Row> c1, c2;
    Poly a = rnd(c1), b = rnd(c2), j = a.join(b), w = a.widen(a.join(b)), as = a;
    Row e((size_t)d + 1);
    for (auto& z : e) z = r.below(5) - 2;
    int x = r.below(d);
    as.assign(x, e);
    auto dumpP = [&](const Poly& p) { return std::string("{\"empty\":") + (p.bottom ? "true" : "false") + ",\"eqs\":" + rows(p.eqs) + ",\"ineqs\":" + rows(p.ineqs) + ",\"lines\":" + rows(p.lines) + ",\"rays\":" + rows(p.rays) + "}"; };
    printf("{\"t\":\"poly\",\"d\":%d,\"c1\":%s,\"c2\":%s,\"a\":%s,\"b\":%s,\"join\":%s,\"widen\":%s,\"x\":%d,\"e\":%s,\"assign\":%s}\n", d, rows(c1).c_str(), rows(c2).c_str(), dumpP(a).c_str(), dumpP(b).c_str(), dumpP(j).c_str(), dumpP(w).c_str(), x, row(e).c_str(), dumpP(as).c_str());
  }
}

int main(int argc, char** argv) {
  if (argc > 2 && !strcmp(argv[1], "dump")) { dump(atoi(argv[2])); return 0; }
  transfer();
  leqMatchesSets();
  floats();
  octagons();
  printf("%zu checks, %zu failures\n", cases, fails);
  return fails != 0;
}
