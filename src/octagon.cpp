#include "octagon.hpp"

#include <algorithm>
#include "dom_int.hpp"

namespace ws {

namespace {
i64 addB(i64 a, i64 b) {
  if (a == Octagon::INF || b == Octagon::INF) return Octagon::INF;
  i64 r;
  if (__builtin_add_overflow(a, b, &r)) return a > 0 ? Octagon::INF : INT64_MIN / 2;
  return r > INT64_MAX / 4 ? Octagon::INF : r;
}
i64 half(i64 a) { return a == Octagon::INF ? a : (a >= 0 ? a / 2 : -((-a + 1) / 2)); }
}  // namespace

void Octagon::close() {
  if (bottom) return;
  int N = 2 * n;
  for (int k = 0; k < N; k++)
    for (int i = 0; i < N; i++) {
      i64 ik = at(i, k);
      if (ik == INF) continue;
      for (int j = 0; j < N; j++) {
        i64 c = addB(ik, at(k, j));
        if (c < at(i, j)) at(i, j) = c;
      }
    }
  for (int i = 0; i < N; i++) {
    i64& u = at(i, i ^ 1);
    if (u != INF) u = 2 * half(u);
  }
  for (int i = 0; i < N; i++)
    if (addB(at(i, i ^ 1), at(i ^ 1, i)) < 0) { bottom = true; return; }
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      i64 c = addB(half(at(i, i ^ 1)), half(at(j ^ 1, j)));
      if (c < at(i, j)) at(i, j) = c;
    }
  for (int i = 0; i < N; i++) {
    if (at(i, i) < 0) { bottom = true; return; }
    at(i, i) = 0;
  }
}

// Incremental closure after tightening entry (i,j): any shorter path uses the new
// edge, its mirror, or both, so one pass over all pairs suffices before strengthening.
void Octagon::tight(int i, int j, i64 c) {
  if (bottom || c >= at(i, j)) return;
  int N = 2 * n;
  int a = j ^ 1, b = i ^ 1;  // mirror edge (a,b)
  std::vector<i64> ti((size_t)N), tj((size_t)N), ta((size_t)N), tb((size_t)N);
  at(i, j) = c;
  at(a, b) = std::min(at(a, b), c);
  if (i == j) { if (c < 0) bottom = true; return; }
  i64 ja = at(j, a), bi = at(b, i);
  for (int k = 0; k < N; k++) { ti[k] = at(k, i); tj[k] = at(j, k); ta[k] = at(k, a); tb[k] = at(b, k); }
  for (int x = 0; x < N; x++) {
    i64 d = addB(ti[x], c);           // x -> i -> j
    i64 e = addB(ta[x], c);           // x -> a -> b
    i64 d2 = addB(addB(d, ja), c);    // ... -> a -> b
    i64 e2 = addB(addB(e, bi), c);    // ... -> i -> j
    i64 toJ = std::min(d, e2), toB = std::min(e, d2);
    if (toJ == INF && toB == INF) continue;
    for (int y = 0; y < N; y++) {
      i64 v = std::min(addB(toJ, tj[y]), addB(toB, tb[y]));
      if (v < at(x, y)) at(x, y) = v;
    }
  }
  for (int x = 0; x < N; x++) {
    i64& u = at(x, x ^ 1);
    if (u != INF) u = 2 * half(u);
  }
  for (int x = 0; x < N; x++)
    if (at(x, x) < 0 || addB(at(x, x ^ 1), at(x ^ 1, x)) < 0) { bottom = true; return; }
  for (int x = 0; x < N; x++) {
    i64 hx = half(at(x, x ^ 1));
    if (hx == INF) continue;
    for (int y = 0; y < N; y++) {
      i64 v = addB(hx, half(at(y ^ 1, y)));
      if (v < at(x, y)) at(x, y) = v;
    }
  }
  for (int x = 0; x < N; x++) at(x, x) = 0;
}

void Octagon::add(int x, int a, int y, int b, i64 c) {
  if (bottom || c == INF) return;
  if (plantedBug == 5 && b != 0) c -= 1;
  if (c > INT64_MAX / 8 || c < -(INT64_MAX / 8)) return;
  if (b == 0) {
    // a*x <= c is V - V' <= 2c
    int i = a > 0 ? 2 * x : 2 * x + 1;
    tight(i, i ^ 1, 2 * c);
    return;
  }
  // a*x + b*y <= c is V_i - V_j <= c with V_i = a*x and V_j = -b*y
  int i = a > 0 ? 2 * x : 2 * x + 1, j = b > 0 ? 2 * y + 1 : 2 * y;
  if (x == y) {
    if (a == b) { add(x, a, 0, 0, c >= 0 ? c / 2 : -((-c + 1) / 2)); return; }
    if (c < 0) bottom = true;
    return;
  }
  tight(i, j, c);
}

void Octagon::forget(int x) {
  if (bottom) return;
  for (int i = 0; i < 2 * n; i++)
    for (int k = 2 * x; k <= 2 * x + 1; k++) { at(i, k) = INF; at(k, i) = INF; }
  at(2 * x, 2 * x) = at(2 * x + 1, 2 * x + 1) = 0;
}

void Octagon::assignShift(int x, i64 lo, i64 hi) {
  if (bottom) return;
  const i64 L = INT64_MAX / 8;
  if (hi > L || hi < -L || lo > L || lo < -L) { forget(x); return; }
  int p = 2 * x, q = p + 1;
  auto sh = [&](int i, int j, i64 d) { i64& e = at(i, j); if (e != INF) e = addB(e, d); };
  for (int k = 0; k < 2 * n; k++) {
    if (k == p || k == q) continue;
    sh(p, k, hi); sh(k, p, -lo); sh(q, k, -lo); sh(k, q, hi);
  }
  sh(p, q, 2 * hi);
  sh(q, p, -2 * lo);
}

void Octagon::assignVar(int x, int sign, int y, i64 c) {
  forget(x);
  add(x, 1, y, -sign, c);
  add(x, -1, y, sign, -c);
}

void Octagon::setRange(int x, i64 lo, i64 hi) {
  if (hi != INF) add(x, 1, 0, 0, hi);
  if (lo != -INF) add(x, -1, 0, 0, -lo);
}
i64 Octagon::upper(int x) const { return half(at(2 * x, 2 * x + 1)); }
i64 Octagon::lower(int x) const { i64 h = half(at(2 * x + 1, 2 * x)); return h == INF ? -INF : -h; }
i64 Octagon::bound(int x, int a, int y, int b) const {
  int i = a > 0 ? 2 * x : 2 * x + 1, j = b > 0 ? 2 * y + 1 : 2 * y;
  return at(i, j);
}

bool Octagon::leq(const Octagon& o) const {
  if (bottom) return true;
  if (o.bottom) return false;
  for (size_t i = 0; i < m.size(); i++) if (m[i] > o.m[i]) return false;
  return true;
}
Octagon Octagon::join(const Octagon& o) const {
  if (bottom) return o;
  if (o.bottom) return *this;
  Octagon r = *this;
  for (size_t i = 0; i < m.size(); i++) r.m[i] = std::max(m[i], o.m[i]);
  if (plantedBug == 6) r = *this;
  return r;
}
Octagon Octagon::meet(const Octagon& o) const {
  if (bottom || o.bottom) { Octagon b(n); b.bottom = true; return b; }
  Octagon r = *this;
  for (size_t i = 0; i < m.size(); i++) r.m[i] = std::min(m[i], o.m[i]);
  r.close();
  return r;
}
// The result is deliberately not closed: closing a widened matrix can undo the
// extrapolation and break termination. The engine caps the chain length as well.
Octagon Octagon::widen(const Octagon& o) const {
  if (bottom) return o;
  if (o.bottom) return *this;
  Octagon r = *this;
  for (size_t i = 0; i < m.size(); i++) if (o.m[i] > m[i]) r.m[i] = INF;
  return r;
}
bool Octagon::contains(const std::vector<i128>& v) const {
  if (bottom) return false;
  for (int i = 0; i < 2 * n; i++)
    for (int j = 0; j < 2 * n; j++) {
      if (at(i, j) == INF) continue;
      i128 a = v[(size_t)(i / 2)] * (i % 2 ? -1 : 1), b = v[(size_t)(j / 2)] * (j % 2 ? -1 : 1);
      if (a - b > at(i, j)) return false;
    }
  return true;
}

}  // namespace ws
