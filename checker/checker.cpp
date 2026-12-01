// Independent certificate checker. It includes nothing from the analyser: its own
// parser, interval arithmetic and difference-bound closure decide whether the listed
// invariants are inductive and whether every claimed-safe operation is safe.
#include <algorithm>
#include <cstdint>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace ws { int checkCertificate(const std::string& text, std::string& report); }

namespace {
using I = __int128;
const I INF = (I)1 << 110;

struct Bad : std::runtime_error { using std::runtime_error::runtime_error; };

I parseInt(const std::string& s) {
  size_t p = s[0] == '-' ? 1 : 0;
  if (p >= s.size() || s.size() > 41) throw Bad("bad integer " + s);
  I v = 0;
  for (; p < s.size(); p++) {
    if (s[p] < '0' || s[p] > '9') throw Bad("bad integer " + s);
    v = v * 10 + (s[p] - '0');
  }
  return s[0] == '-' ? -v : v;
}
int parseSmall(const std::string& s) {
  I v = parseInt(s);
  if (v < 0 || v > 10000000) throw Bad("index out of range " + s);
  return (int)v;
}

struct Ty { int bits; bool sgn; bool isBool; I lo() const { return sgn ? -((I)1 << (bits - 1)) : 0; } I hi() const { return isBool ? 1 : ((I)1 << (bits - (sgn ? 1 : 0))) - 1; } };
Ty parseTy(const std::string& s) {
  if (s == "b1") return {8, false, true};
  int b = s.size() > 1 ? parseSmall(s.substr(1)) : 0;
  if ((s[0] != 'i' && s[0] != 'u') || (b != 8 && b != 16 && b != 32 && b != 64)) throw Bad("bad type " + s);
  return {b, s[0] == 'i', false};
}

struct Lin { std::map<int, I> t; I c = 0; };
struct Res { I lo, hi; Lin l; };

struct Sys {  // integer symbols with an octagonal constraint matrix
  int n = 0;
  std::vector<std::vector<I>> m;
  bool dirty = false, empty = false;
  int fresh(I lo, I hi) {
    for (auto& r : m) { r.push_back(INF); r.push_back(INF); }
    m.emplace_back((size_t)(2 * n + 2), INF);
    m.emplace_back((size_t)(2 * n + 2), INF);
    m[(size_t)(2 * n)][(size_t)(2 * n)] = m[(size_t)(2 * n + 1)][(size_t)(2 * n + 1)] = 0;
    n++;
    bound(n - 1, 1, hi);
    bound(n - 1, -1, -lo);
    if (lo > hi) empty = true;
    return n - 1;
  }
  void edge(int i, int j, I c) {
    if (c < m[(size_t)i][(size_t)j]) { m[(size_t)i][(size_t)j] = c; m[(size_t)(j ^ 1)][(size_t)(i ^ 1)] = c; dirty = true; }
  }
  void bound(int x, int sg, I c) { if (c < INF) { int i = 2 * x + (sg < 0); edge(i, i ^ 1, 2 * c); } }
  void pair(int x, int sx, int y, int sy, I c) { if (c < INF) edge(2 * x + (sx < 0), 2 * y + (sy > 0), c); }
  static I add(I a, I b) { return a >= INF || b >= INF ? INF : a + b; }
  static I half(I a) { return a >= INF ? INF : (a >= 0 ? a / 2 : -((-a + 1) / 2)); }
  void close() {
    if (!dirty || empty) return;
    dirty = false;
    int N = 2 * n;
    for (int k = 0; k < N; k++) for (int i = 0; i < N; i++) {
      I a = m[(size_t)i][(size_t)k];
      if (a >= INF) continue;
      for (int j = 0; j < N; j++) { I c = add(a, m[(size_t)k][(size_t)j]); if (c < m[(size_t)i][(size_t)j]) m[(size_t)i][(size_t)j] = c; }
    }
    for (int i = 0; i < N; i++) { I& u = m[(size_t)i][(size_t)(i ^ 1)]; if (u < INF) u = 2 * half(u); }
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
      I c = add(half(m[(size_t)i][(size_t)(i ^ 1)]), half(m[(size_t)(j ^ 1)][(size_t)j]));
      if (c < m[(size_t)i][(size_t)j]) m[(size_t)i][(size_t)j] = c;
    }
    for (int i = 0; i < N; i++) if (m[(size_t)i][(size_t)i] < 0 || add(m[(size_t)i][(size_t)(i ^ 1)], m[(size_t)(i ^ 1)][(size_t)i]) < 0) empty = true;
  }
  I up(int x, int sg) { close(); int i = 2 * x + (sg < 0); return half(m[(size_t)i][(size_t)(i ^ 1)]); }
  I up2(int x, int sx, int y, int sy) { close(); return m[(size_t)(2 * x + (sx < 0))][(size_t)(2 * y + (sy > 0))]; }
  // Upper bound of a linear form: best split into one pair and single bounds.
  I max(const Lin& l) {
    close();
    auto single = [&](int s, I k) -> I { I u = up(s, k > 0 ? 1 : -1); return u >= INF ? INF : u * (k > 0 ? k : -k); };
    I sum = l.c;
    for (auto& [s, k] : l.t) { I v = single(s, k); sum = v >= INF || sum >= INF ? INF : sum + v; }
    if (l.t.size() >= 2 && l.t.size() <= 5) for (auto a = l.t.begin(); a != l.t.end(); ++a) for (auto b = std::next(a); b != l.t.end(); ++b) {
      if ((a->second != 1 && a->second != -1) || (b->second != 1 && b->second != -1)) continue;
      I v = up2(a->first, (int)a->second, b->first, (int)b->second);
      if (v >= INF) continue;
      v += l.c;
      for (auto& [s, k] : l.t) if (s != a->first && s != b->first) { I w = single(s, k); v = w >= INF || v >= INF ? INF : v + w; }
      sum = std::min(sum, v);
    }
    return sum;
  }
  void le0(const Lin& l) {  // assume l <= 0
    if (l.t.empty()) { if (l.c > 0) empty = true; return; }
    close();
    // interval propagation into each term
    std::vector<std::pair<int, std::pair<int, I>>> todo;
    for (auto& [s, k] : l.t) {
      Lin rest;
      rest.c = -l.c;
      for (auto& [s2, k2] : l.t) if (s2 != s) rest.t[s2] = -k2;
      I r = max(rest);  // k*s <= r
      if (r >= INF) continue;
      I ak = k > 0 ? k : -k;
      I q = r >= 0 ? r / ak : -((-r + ak - 1) / ak);
      todo.push_back({s, {k > 0 ? 1 : -1, q}});
    }
    for (auto& x : todo) bound(x.first, x.second.first, x.second.second);
    if (l.t.size() == 2) {
      auto a = l.t.begin(), b = std::next(a);
      if ((a->second == 1 || a->second == -1) && (b->second == 1 || b->second == -1)) pair(a->first, (int)a->second, b->first, (int)b->second, -l.c);
    }
  }
};

Lin lsub(const Lin& a, const Lin& b) {
  Lin r = a;
  r.c -= b.c;
  for (auto& [s, k] : b.t) { r.t[s] -= k; if (r.t[s] == 0) r.t.erase(s); }
  return r;
}
Lin lscale(const Lin& a, I k) {
  Lin r;
  if (k == 0) return r;
  r.c = a.c * k;
  for (auto& [s, x] : a.t) r.t[s] = x * k;
  return r;
}

struct Inv { bool reach = false; std::map<int, std::pair<I, I>> range; struct O { int a, x, b, y; I c; }; std::vector<O> oct; std::vector<std::vector<std::string>> body; };

struct Unit { std::string name; std::vector<Ty> vars; std::vector<Inv> blocks; };

struct Checker {
  std::string report;
  size_t edges = 0, verified = 0, obligations = 0, proved = 0, inputs = 0, guards = 0, failures = 0;
  Sys s;
  std::map<int, Lin> env;
  std::string where;

  void fail(const std::string& m) { if (failures++ < 40) report += where + ": " + m + "\n"; }

  Res mk(const Lin& l) {
    I hi = s.max(l), lo = -s.max(lscale(l, -1));
    return {lo, hi, l};
  }
  Res opaque(I lo, I hi) {
    if (lo == hi) { Lin l; l.c = lo; return {lo, lo, l}; }
    Lin l;
    l.t[s.fresh(lo, hi)] = 1;
    return {lo, hi, l};
  }
  Res wrap(Res r, const Ty& t) {
    if (r.lo >= t.lo() && r.hi <= t.hi()) return r;
    if (t.isBool) return r.lo > 0 || r.hi < 0 ? opaque(1, 1) : opaque(0, 1);
    I M = (I)1 << t.bits;
    if (r.hi - r.lo < M && r.lo > -INF && r.hi < INF) {
      I d = (r.lo - t.lo()) % M;
      if (d < 0) d += M;
      I k = d - (r.lo - t.lo());
      if (r.hi + k <= t.hi()) { Lin l = r.l; l.c += k; return {r.lo + k, r.hi + k, l}; }
    }
    return opaque(t.lo(), t.hi());
  }
  static I mulS(I a, I b) {
    I r;
    if (__builtin_mul_overflow(a, b, &r) || r > INF || r < -INF) return (a < 0) == (b < 0) ? INF : -INF;
    return r;
  }
  static I mask(I v) { I m = 0; while (m < v) m = 2 * m + 1; return m; }

  void obligation(bool ok, char flag, const std::string& what) {
    if (flag == '!') return;
    obligations++;
    if (ok || s.empty) proved++;
    else fail("cannot verify " + what);
  }

  Res eval(const std::vector<std::string>& k, size_t& p) {
    auto tok = [&]() -> const std::string& { if (p >= k.size()) throw Bad("truncated expression"); return k[p++]; };
    std::string h = tok();
    if (h == "i") { Lin l; l.c = parseInt(tok()); return {l.c, l.c, l}; }
    if (h == "v") {
      int v = parseSmall(tok());
      if (!env.count(v)) throw Bad("read of a variable without a value");
      return mk(env[v]);
    }
    if (h == "in") { I a = parseInt(tok()), b = parseInt(tok()); inputs++; return opaque(a, b); }
    if (h == "c") { Ty t = parseTy(tok()); Res a = eval(k, p); if (t.isBool) return a.lo > 0 || a.hi < 0 ? opaque(1, 1) : a.lo == 0 && a.hi == 0 ? opaque(0, 0) : (a.lo >= 0 && a.hi <= 1) ? a : opaque(0, 1); return wrap(a, t); }
    if (h == "n") {
      Ty t = parseTy(tok());
      char f = tok()[0];
      Res a = eval(k, p);
      Res r{-a.hi, -a.lo, lscale(a.l, -1)};
      return settle(r, t, f, "negation");
    }
    if (h == "~") { Ty t = parseTy(tok()); tok(); Res a = eval(k, p); Res r{-a.hi - 1, -a.lo - 1, lscale(a.l, -1)}; r.l.c -= 1; return wrap(r, t); }
    if (h != "b") throw Bad("bad expression head " + h);
    std::string op = tok();
    Ty t = parseTy(tok());
    char f = tok()[0];
    Res a = eval(k, p), b = eval(k, p);
    if (op == "+") { Res r = mk(lsub(a.l, lscale(b.l, -1))); r.lo = std::max(r.lo, a.lo + b.lo); r.hi = std::min(r.hi, a.hi + b.hi); return settle(r, t, f, "addition"); }
    if (op == "-") { Res r = mk(lsub(a.l, b.l)); r.lo = std::max(r.lo, a.lo - b.hi); r.hi = std::min(r.hi, a.hi - b.lo); return settle(r, t, f, "subtraction"); }
    if (op == "*") {
      I q[4] = {mulS(a.lo, b.lo), mulS(a.lo, b.hi), mulS(a.hi, b.lo), mulS(a.hi, b.hi)};
      Res r;
      r.lo = *std::min_element(q, q + 4);
      r.hi = *std::max_element(q, q + 4);
      const I K = (I)1 << 40;
      if (b.l.t.empty() && b.l.c < K && b.l.c > -K) r.l = lscale(a.l, b.l.c);
      else if (a.l.t.empty() && a.l.c < K && a.l.c > -K) r.l = lscale(b.l, a.l.c);
      else { Res o = opaque(r.lo, r.hi); r.l = o.l; }
      return settle(r, t, f, "multiplication");
    }
    if (op == "/" || op == "%") {
      bool z = b.lo <= 0 && b.hi >= 0;
      bool ov = t.sgn && a.lo <= t.lo() && b.lo <= -1 && b.hi >= -1;
      obligation(!z && !ov, f, "division");
      if (op == "/") {
        I lo = INF, hi = -INF;
        auto part = [&](I x, I y) { if (x > y) return; for (I n : {a.lo, a.hi}) for (I d : {x, y}) { lo = std::min(lo, n / d); hi = std::max(hi, n / d); } };
        part(b.lo, std::min<I>(b.hi, -1));
        part(std::max<I>(b.lo, 1), b.hi);
        if (lo > hi) { s.empty = true; return opaque(0, 0); }
        return opaque(std::max(lo, t.lo()), std::min(hi, t.hi()));
      }
      I M = std::max(b.hi, -b.lo);
      I mn = b.lo > 0 ? b.lo : b.hi < 0 ? -b.hi : 1;
      if (M <= 0) { s.empty = true; return opaque(0, 0); }
      if (a.lo > -mn && a.hi < mn) return a;
      return opaque(a.lo < 0 ? std::max(a.lo, -(M - 1)) : 0, a.hi > 0 ? std::min(a.hi, M - 1) : 0);
    }
    if (op == "<<" || op == ">>") {
      bool in = b.lo >= 0 && b.hi < t.bits;
      I bl = std::max<I>(b.lo, 0), bh = std::min<I>(b.hi, t.bits - 1);
      if (bl > bh) { obligation(false, f, "shift count"); s.empty = true; return opaque(0, 0); }
      if (op == ">>") {
        obligation(in, f, "shift count");
        I q[4] = {a.lo >> (int)bl, a.lo >> (int)bh, a.hi >> (int)bl, a.hi >> (int)bh};
        return opaque(*std::min_element(q, q + 4), *std::max_element(q, q + 4));
      }
      I al = t.sgn ? std::max<I>(a.lo, 0) : a.lo;
      I q[4] = {mulS(al, (I)1 << (int)bl), mulS(al, (I)1 << (int)bh), mulS(a.hi, (I)1 << (int)bl), mulS(a.hi, (I)1 << (int)bh)};
      Res r{*std::min_element(q, q + 4), *std::max_element(q, q + 4), {}};
      if (t.sgn) obligation(in && a.lo >= 0 && r.hi <= t.hi(), f, "left shift");
      else obligation(in, f, "shift count");
      if (bl == bh && al == a.lo) r.l = lscale(a.l, (I)1 << (int)bl); else r.l = opaque(r.lo, r.hi).l;
      if (t.sgn) { r.lo = std::max(r.lo, t.lo()); r.hi = std::min(r.hi, t.hi()); if (r.lo > r.hi) { s.empty = true; return opaque(0, 0); } return r; }
      return wrap(r, t);
    }
    if (op == "&" || op == "|" || op == "^") {
      I lo = t.lo(), hi = t.hi();
      if (op == "&") { if (a.lo >= 0 || b.lo >= 0) lo = 0; if (a.lo >= 0) hi = std::min(hi, a.hi); if (b.lo >= 0) hi = std::min(hi, b.hi); }
      else if (a.lo >= 0 && b.lo >= 0) { hi = std::min(hi, mask(std::max(a.hi, b.hi))); lo = op == "|" ? std::max(a.lo, b.lo) : 0; }
      if (a.lo == a.hi && b.lo == b.hi) { int64_t x = (int64_t)a.lo, y = (int64_t)b.lo, z = op == "&" ? x & y : op == "|" ? x | y : x ^ y; I v = t.sgn ? (I)z : (I)(uint64_t)z; if (v >= t.lo() && v <= t.hi()) lo = hi = v; }
      return opaque(lo, hi);
    }
    // comparisons
    Lin d = lsub(a.l, b.l);
    I hi = std::min(s.max(d), a.hi - b.lo), lo = std::max(-s.max(lscale(d, -1)), a.lo - b.hi);
    int v = -1;
    if (op == "<") v = hi < 0 ? 1 : lo >= 0 ? 0 : -1;
    else if (op == "<=") v = hi <= 0 ? 1 : lo > 0 ? 0 : -1;
    else if (op == ">") v = lo > 0 ? 1 : hi <= 0 ? 0 : -1;
    else if (op == ">=") v = lo >= 0 ? 1 : hi < 0 ? 0 : -1;
    else if (op == "==") v = lo == 0 && hi == 0 ? 1 : lo > 0 || hi < 0 ? 0 : -1;
    else if (op == "!=") v = lo == 0 && hi == 0 ? 0 : lo > 0 || hi < 0 ? 1 : -1;
    else throw Bad("bad operator " + op);
    return v < 0 ? opaque(0, 1) : opaque(v, v);
  }
  Res settle(Res r, const Ty& t, char f, const char* what) {
    if (!t.sgn) return wrap(r, t);
    obligation(r.lo >= t.lo() && r.hi <= t.hi(), f, std::string(what) + " without overflow");
    r.lo = std::max(r.lo, t.lo());
    r.hi = std::min(r.hi, t.hi());
    if (r.lo > r.hi) { s.empty = true; return opaque(0, 0); }
    return r;
  }

  void assumeOp(const std::string& op, const Lin& d) {
    Lin e = d, n = lscale(d, -1);
    if (op == "<") { e.c += 1; s.le0(e); }
    else if (op == "<=") s.le0(e);
    else if (op == ">") { n.c += 1; s.le0(n); }
    else if (op == ">=") s.le0(n);
    else if (op == "==") { s.le0(e); s.le0(n); }
    else {  // !=: only useful when one side of zero is already excluded
      I hi = s.max(d), lo = -s.max(n);
      if (hi == 0) { e.c += 1; s.le0(e); }
      if (lo == 0) { n.c += 1; s.le0(n); }
    }
  }
  static std::string flip(const std::string& op) {
    if (op == "<") return ">="; if (op == "<=") return ">"; if (op == ">") return "<="; if (op == ">=") return "<"; if (op == "==") return "!="; return "==";
  }
  // Assumes the expression starting at p to be true or false.
  void assume(const std::vector<std::string>& k, size_t p, bool truth) {
    static const std::vector<std::string> cmp{"<", "<=", ">", ">=", "==", "!="};
    if (p + 4 < k.size() && k[p] == "b" && std::find(cmp.begin(), cmp.end(), k[p + 1]) != cmp.end()) {
      std::string op = truth ? k[p + 1] : flip(k[p + 1]);
      size_t q = p + 4;
      size_t lhs = q;
      Res a = eval(k, q), b = eval(k, q);
      // (c != 0) and (c == 0) around another condition
      if ((k[p + 1] == "!=" || k[p + 1] == "==") && b.lo == 0 && b.hi == 0 && k[lhs] == "b" && std::find(cmp.begin(), cmp.end(), k[lhs + 1]) != cmp.end()) { assume(k, lhs, (k[p + 1] == "!=") == truth); return; }
      if (a.lo > a.hi || b.lo > b.hi) { s.empty = true; return; }
      assumeOp(op, lsub(a.l, b.l));
      I lo = a.lo - b.hi, hi = a.hi - b.lo;
      if ((op == "<" && lo >= 0) || (op == "<=" && lo > 0) || (op == ">" && hi <= 0) || (op == ">=" && hi < 0) || (op == "==" && (lo > 0 || hi < 0)) || (op == "!=" && lo == 0 && hi == 0)) s.empty = true;
      return;
    }
    if (k[p] == "c") { size_t q = p + 2; Res a = eval(k, q); if (a.lo >= -((I)1 << 30) && a.hi < ((I)1 << 30) ) { assume(k, p + 2, truth); return; } }
    size_t q = p;
    Res a = eval(k, q);
    if ((truth && a.lo == 0 && a.hi == 0) || (!truth && (a.lo > 0 || a.hi < 0))) { s.empty = true; return; }
    assumeOp(truth ? "!=" : "==", a.l);
  }

  void arrive(const Unit& u, int target) {
    edges++;
    s.close();
    if (s.empty) { verified++; return; }
    if (target < 0 || target >= (int)u.blocks.size()) throw Bad("bad block");
    const Inv& v = u.blocks[(size_t)target];
    std::string w = where;
    where += " -> b" + std::to_string(target);
    size_t before = failures;
    if (!v.reach) fail("edge into a block claimed unreachable");
    for (auto& [x, r] : v.range) {
      if (!env.count(x)) { fail("variable " + std::to_string(x) + " may be uninitialised"); continue; }
      Res q = mk(env[x]);
      if (q.lo < r.first || q.hi > r.second) fail("range of variable " + std::to_string(x));
    }
    for (auto& o : v.oct) {
      if (!env.count(o.x) || !env.count(o.y)) { fail("relation over an uninitialised variable"); continue; }
      Lin l = lsub(lscale(env[o.x], o.a), lscale(env[o.y], -o.b));
      if (s.max(l) > o.c) fail("relation between variables " + std::to_string(o.x) + " and " + std::to_string(o.y));
    }
    if (failures == before) verified++;
    where = w;
  }

  void block(const Unit& u, int b) {
    const Inv& v = u.blocks[(size_t)b];
    if (!v.reach) return;
    s = Sys();
    env.clear();
    for (auto& [x, r] : v.range) { Lin l; if (r.first == r.second) l.c = r.first; else l.t[s.fresh(r.first, r.second)] = 1; env[x] = l; }
    for (auto& o : v.oct) {
      if (!env.count(o.x) || !env.count(o.y)) throw Bad("relation over a variable without a range");
      Lin l = lsub(lscale(env[o.x], o.a), lscale(env[o.y], -o.b));
      l.c -= o.c;
      s.le0(l);
    }
    where = u.name + " b" + std::to_string(b);
    for (auto& k : v.body) {
      const std::string& h = k[0];
      if (h == "set") {
        size_t p = 2;
        Res r = eval(k, p);
        if (p != k.size()) throw Bad("trailing text");
        int x = parseSmall(k.at(1));
        if (x >= (int)u.vars.size()) throw Bad("bad variable");
        // Keep the interval even when it is tighter than the linear form shows.
        Res q = mk(r.l);
        if (r.lo > q.lo || r.hi < q.hi) { Lin a = r.l, c = lscale(r.l, -1); a.c -= r.hi; c.c += r.lo; s.le0(a); s.le0(c); }
        env[x] = r.l;
      } else if (h == "drop") env.erase(parseSmall(k.at(1)));
      else if (h == "eval") { size_t p = 1; eval(k, p); }
      else if (h == "index") {
        size_t p = 3;
        Res r = eval(k, p);
        obligation(r.lo >= 0 && r.hi <= parseInt(k.at(2)), k.at(1)[0], "array index");
      } else if (h == "guard") { guards++; assume(k, 1, true); }
      else if (h == "prove") {
        Sys save = s;
        assume(k, 1, false);
        s.close();
        bool ok = s.empty;
        s = save;
        obligation(ok, '.', "assertion");
        assume(k, 1, true);
      } else if (h == "jump") { arrive(u, parseSmall(k.at(1))); return; }
      else if (h == "br") {
        Sys save = s;
        assume(k, 3, true);
        arrive(u, parseSmall(k.at(1)));
        s = save;
        assume(k, 3, false);
        arrive(u, parseSmall(k.at(2)));
        return;
      } else if (h == "switch") {
        size_t n = (size_t)parseSmall(k.at(1)), p = 2;
        std::vector<std::pair<I, int>> cs;
        for (size_t c = 0; c < n; c++) { cs.push_back({parseInt(k.at(p)), parseSmall(k.at(p + 1))}); p += 2; }
        int def = parseSmall(k.at(p++));
        Res r = eval(k, p);
        Sys save = s, d = s;
        for (auto& c : cs) {
          s = save;
          Lin l = r.l;
          l.c -= c.first;
          if (c.first < r.lo || c.first > r.hi) s.empty = true;
          assumeOp("==", l);
          arrive(u, c.second);
          s = d;
          assumeOp("!=", l);
          d = s;
        }
        s = d;
        arrive(u, def);
        return;
      } else if (h == "stop") return;
      else throw Bad("unknown step " + h);
    }
    throw Bad("block without an end");
  }

  int run(const std::string& text) {
    std::istringstream in(text);
    std::string ln;
    if (!std::getline(in, ln) || ln != "wardstone-certificate 1") throw Bad("not a certificate");
    size_t units = 0;
    Unit u;
    bool open = false;
    int cur = -1;
    bool body = false;
    while (std::getline(in, ln)) {
      std::istringstream ls(ln);
      std::vector<std::string> k;
      for (std::string w; ls >> w;) k.push_back(w);
      if (k.empty()) continue;
      const std::string& h = k[0];
      if (h == "unit") {
        if (open) throw Bad("unit inside a unit");
        u = Unit();
        u.name = k.at(1);
        int n = parseSmall(k.at(2));
        if (n < 1 || n > 1000000) throw Bad("bad block count");
        u.blocks.resize((size_t)n);
        open = true;
        cur = -1;
      } else if (!open) throw Bad("text outside a unit");
      else if (h == "var") { if (parseSmall(k.at(1)) != (int)u.vars.size()) throw Bad("bad variable order"); u.vars.push_back(parseTy(k.at(2))); }
      else if (h == "block") {
        if (parseSmall(k.at(1)) != cur + 1 || cur + 1 >= (int)u.blocks.size()) throw Bad("bad block order");
        cur++;
        u.blocks[(size_t)cur].reach = k.at(2) == "1";
        body = false;
      } else if (h == "end") {
        if (cur + 1 != (int)u.blocks.size()) throw Bad("missing blocks");
        units++;
        for (int b = 0; b < (int)u.blocks.size(); b++) block(u, b);
        open = false;
      } else if (cur < 0) throw Bad("text before the first block");
      else if (h == "range") { if (body) throw Bad("invariant after body"); int x = parseSmall(k.at(1)); if (x >= (int)u.vars.size()) throw Bad("bad variable"); u.blocks[(size_t)cur].range[x] = {parseInt(k.at(2)), parseInt(k.at(3))}; }
      else if (h == "oct") {
        if (body) throw Bad("invariant after body");
        Inv::O o{(int)parseInt(k.at(1)), parseSmall(k.at(2)), (int)parseInt(k.at(3)), parseSmall(k.at(4)), parseInt(k.at(5))};
        if ((o.a != 1 && o.a != -1) || (o.b != 1 && o.b != -1) || o.x == o.y) throw Bad("bad relation");
        u.blocks[(size_t)cur].oct.push_back(o);
      } else if (h == "body") body = true;
      else { if (!body) throw Bad("step before body"); u.blocks[(size_t)cur].body.push_back(k); }
    }
    if (open) throw Bad("unterminated unit");
    report += std::to_string(units) + " units, " + std::to_string(edges) + " edges (" + std::to_string(verified) + " inductive), " + std::to_string(obligations) + " safety obligations (" +
              std::to_string(proved) + " verified), " + std::to_string(inputs) + " assumed input ranges, " + std::to_string(guards) + " guards, " + std::to_string(failures) + " failures\n";
    report += failures ? "certificate REJECTED\n" : "certificate accepted\n";
    return failures ? 1 : 0;
  }
};
}  // namespace

int ws::checkCertificate(const std::string& text, std::string& report) {
  Checker c;
  try {
    int rc = c.run(text);
    report = c.report;
    return rc;
  } catch (Bad& e) {
    report = c.report + "malformed certificate: " + e.what() + "\n";
    return 2;
  } catch (std::out_of_range&) {
    report = c.report + "malformed certificate: truncated line\n";
    return 2;
  }
}
