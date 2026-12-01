#include "polyhedra.hpp"

#include <algorithm>
#include "dom_int.hpp"

namespace ws {

namespace {
i128 mulC(i128 a, i128 b) {
  i128 r;
  if (__builtin_mul_overflow(a, b, &r)) throw PolyOverflow{};
  return r;
}
i128 addC(i128 a, i128 b) {
  i128 r;
  if (__builtin_add_overflow(a, b, &r)) throw PolyOverflow{};
  return r;
}
i128 dot(const Row& a, const Row& b) {
  i128 s = 0;
  for (size_t i = 0; i < a.size(); i++) if (a[i] && b[i]) s = addC(s, mulC(a[i], b[i]));
  return s;
}
i128 absv(i128 a) { return a < 0 ? -a : a; }
void norm(Row& r) {
  i128 g = 0;
  for (i128 x : r) { i128 a = absv(x), b = g; while (b) { i128 t = a % b; a = b; b = t; } g = a; }
  if (g > 1) for (i128& x : r) x /= g;
}
// a*x + b*y
Row comb(i128 a, const Row& x, i128 b, const Row& y) {
  Row r(x.size());
  for (size_t i = 0; i < x.size(); i++) r[i] = addC(mulC(a, x[i]), mulC(b, y[i]));
  norm(r);
  return r;
}
bool zero(const Row& r) { for (i128 x : r) if (x) return false; return true; }
Row negR(Row r) { for (i128& x : r) x = -x; return r; }
}  // namespace

void cone(int dim, const std::vector<Row>& eqs, const std::vector<Row>& ineqs, std::vector<Row>& lines, std::vector<Row>& rays) {
  lines.clear();
  rays.clear();
  for (int i = 0; i < dim; i++) { Row r((size_t)dim, 0); r[(size_t)i] = 1; lines.push_back(r); }
  std::vector<Row> done;  // inequalities processed so far, for the adjacency test
  auto step = [&](const Row& a, bool eq) {
    int li = -1;
    for (size_t i = 0; i < lines.size(); i++) if (dot(a, lines[i]) != 0) { li = (int)i; break; }
    if (li >= 0) {
      Row l = lines[(size_t)li];
      lines.erase(lines.begin() + li);
      i128 al = dot(a, l);
      if (al < 0) { l = negR(l); al = -al; }
      for (auto& x : lines) { i128 ax = dot(a, x); if (ax) x = comb(al, x, -ax, l); }
      for (auto& x : rays) { i128 ax = dot(a, x); if (ax) x = comb(al, x, -ax, l); }
      if (!eq) rays.push_back(l);
      if (!eq) done.push_back(a);
      return;
    }
    std::vector<Row> keep, pos, neg;
    for (auto& x : rays) {
      i128 v = dot(a, x);
      if (v > 0) pos.push_back(x); else if (v < 0) neg.push_back(x); else keep.push_back(x);
    }
    std::vector<std::vector<bool>> sat;
    auto sats = [&](const Row& x) { std::vector<bool> s; for (auto& c : done) s.push_back(dot(c, x) == 0); return s; };
    std::vector<std::vector<bool>> sp, sn, sk;
    for (auto& x : pos) sp.push_back(sats(x));
    for (auto& x : neg) sn.push_back(sats(x));
    for (auto& x : keep) sk.push_back(sats(x));
    std::vector<Row> out = keep;
    if (!eq) out.insert(out.end(), pos.begin(), pos.end());
    for (size_t i = 0; i < pos.size(); i++)
      for (size_t j = 0; j < neg.size(); j++) {
        auto covers = [&](const std::vector<bool>& s) {
          for (size_t k = 0; k < s.size(); k++) if (sp[i][k] && sn[j][k] && !s[k]) return false;
          return true;
        };
        bool adj = true;
        for (size_t k = 0; adj && k < pos.size(); k++) if (k != i && covers(sp[k])) adj = false;
        for (size_t k = 0; adj && k < neg.size(); k++) if (k != j && covers(sn[k])) adj = false;
        for (size_t k = 0; adj && k < keep.size(); k++) if (covers(sk[k])) adj = false;
        if (adj) out.push_back(comb(dot(a, pos[i]), neg[j], -dot(a, neg[j]), pos[i]));
      }
    rays = out;
    done.push_back(a);
    if (rays.size() > 200) throw PolyOverflow{};
  };
  for (auto& e : eqs) step(e, true);
  for (auto& c : ineqs) step(c, false);
  for (auto& r : rays) norm(r);
  for (auto& r : lines) norm(r);
}

Poly::Poly(int dim) : d(dim) { setTop(); }

void Poly::setTop() {
  bottom = false;
  eqs.clear();
  Row pos((size_t)d + 1, 0);
  pos[0] = 1;
  ineqs = {pos};
  rays = {pos};
  lines.clear();
  for (int i = 1; i <= d; i++) { Row r((size_t)d + 1, 0); r[(size_t)i] = 1; lines.push_back(r); }
}

void Poly::finish() {
  bottom = true;
  for (auto& r : rays) if (r[0] > 0) bottom = false;
}

void Poly::consFromGens() {
  std::vector<Row> l, r;
  // The dual cone: rows c with c.line == 0 and c.ray >= 0.
  cone(d + 1, lines, rays, l, r);
  eqs = l;
  ineqs = r;
  if (ineqs.size() > 24) throw PolyOverflow{};
}

void Poly::addConstraint(const Row& r0, bool eq) {
  if (bottom) return;
  Row r = r0;
  norm(r);
  bool all = true;
  for (auto& g : lines) if (dot(r, g) != 0) all = false;
  for (auto& g : rays) { i128 v = dot(r, g); if (v < 0 || (eq && v != 0)) all = false; }
  if (all) return;
  std::vector<Row> e2 = eqs, i2 = ineqs;
  (eq ? e2 : i2).push_back(r);
  Row pos((size_t)d + 1, 0);
  pos[0] = 1;
  i2.push_back(pos);
  cone(d + 1, e2, i2, lines, rays);
  finish();
  if (!bottom) consFromGens();
}

void Poly::forget(int x) {
  if (bottom) return;
  Row r((size_t)d + 1, 0);
  r[(size_t)x + 1] = 1;
  lines.push_back(r);
  consFromGens();
  std::vector<Row> i2 = ineqs;
  Row pos((size_t)d + 1, 0);
  pos[0] = 1;
  i2.push_back(pos);
  cone(d + 1, eqs, i2, lines, rays);
}

void Poly::assign(int x, const Row& e) {
  if (bottom) return;
  if (zero(e) || e[(size_t)x + 1] == 0) {
    forget(x);
    Row c = negR(e);
    c[(size_t)x + 1] = addC(c[(size_t)x + 1], 1);
    addConstraint(c, true);
    return;
  }
  for (auto& g : lines) { i128 v = dot(e, g); g[(size_t)x + 1] = v; norm(g); }
  for (auto& g : rays) { i128 v = dot(e, g); g[(size_t)x + 1] = v; norm(g); }
  lines.erase(std::remove_if(lines.begin(), lines.end(), zero), lines.end());
  consFromGens();
}

Poly Poly::join(const Poly& o) const {
  if (bottom) return o;
  if (o.bottom) return *this;
  Poly r = *this;
  r.lines.insert(r.lines.end(), o.lines.begin(), o.lines.end());
  r.rays.insert(r.rays.end(), o.rays.begin(), o.rays.end());
  r.consFromGens();
  std::vector<Row> i2 = r.ineqs;
  Row pos((size_t)d + 1, 0);
  pos[0] = 1;
  i2.push_back(pos);
  cone(d + 1, r.eqs, i2, r.lines, r.rays);
  return r;
}

static bool satisfied(const Row& c, bool eq, const Poly& p) {
  for (auto& g : p.lines) if (dot(c, g) != 0) return false;
  for (auto& g : p.rays) { i128 v = dot(c, g); if (v < 0 || (eq && v != 0)) return false; }
  return true;
}

Poly Poly::widen(const Poly& o) const {
  if (bottom) return o;
  if (o.bottom) return *this;
  Poly r(d);
  std::vector<Row> ks;
  for (auto& c : ineqs) if (satisfied(c, false, o)) ks.push_back(c);
  for (auto& c : eqs) {
    if (satisfied(c, true, o)) { ks.push_back(c); ks.push_back(negR(c)); continue; }
    if (satisfied(c, false, o)) ks.push_back(c);
    if (satisfied(negR(c), false, o)) ks.push_back(negR(c));
  }
  for (auto& c : ks) r.addConstraint(c, false);
  return r;
}

bool Poly::leq(const Poly& o) const {
  if (bottom) return true;
  if (o.bottom) return false;
  for (auto& c : o.eqs) if (!satisfied(c, true, *this)) return false;
  for (auto& c : o.ineqs) if (!satisfied(c, false, *this)) return false;
  return true;
}

bool Poly::maxOf(const Row& e, i128& num, i128& den) const {
  for (auto& g : lines) if (dot(e, g) != 0) return false;
  bool any = false;
  for (auto& g : rays) {
    i128 v = dot(e, g);
    if (g[0] == 0) { if (v > 0) return false; continue; }
    if (!any || mulC(v, den) > mulC(num, g[0])) { num = v; den = g[0]; any = true; }
  }
  return any;
}

bool Poly::contains(const std::vector<i128>& p) const {
  if (bottom) return false;
  Row x{1};
  x.insert(x.end(), p.begin(), p.end());
  for (auto& c : eqs) if (dot(c, x) != 0) return false;
  for (auto& c : ineqs) if (dot(c, x) < 0) return false;
  return true;
}

std::string Poly::str(const std::vector<std::string>& names) const {
  if (bottom) return "empty";
  std::string s;
  auto put = [&](const Row& c, bool eq) {
    std::string t;
    bool any = false;
    for (int i = 1; i <= d; i++) {
      i128 k = c[(size_t)i];
      if (!k) continue;
      t += (k < 0 ? (any ? " - " : "-") : (any ? " + " : ""));
      if (absv(k) != 1) t += str128(absv(k)) + "*";
      t += names[(size_t)i - 1];
      any = true;
    }
    if (!any) return;
    s += (s.empty() ? "" : ", ") + t + (eq ? " = " : " >= ") + str128(-c[0]);
  };
  for (auto& c : eqs) put(c, true);
  for (auto& c : ineqs) put(c, false);
  return s;
}

}  // namespace ws
