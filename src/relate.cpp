// Linear forms, the relational domains, guards and backward refinement.
#include <algorithm>
#include <cmath>
#include "analyzer.hpp"

namespace ws {

namespace {
const i128 BIG = (i128)1 << 61;
void addTerm(Lin& l, int v, i128 k) {
  for (size_t i = 0; i < l.t.size(); i++) if (l.t[i].first == v) {
    l.t[i].second += k;
    if (l.t[i].second == 0) l.t.erase(l.t.begin() + (long)i);
    return;
  }
  if (k) l.t.push_back({v, k});
}
Lin sub(const Lin& a, const Lin& b) {
  Lin r = a;
  r.lo -= b.hi;
  r.hi -= b.lo;
  for (auto& t : b.t) addTerm(r, t.first, -t.second);
  return r;
}
Lin scale(const Lin& a, i128 k) {
  Lin r;
  if (k == 0) return r;
  for (auto& t : a.t) r.t.push_back({t.first, t.second * k});
  r.lo = std::min(a.lo * k, a.hi * k);
  r.hi = std::max(a.lo * k, a.hi * k);
  return r;
}
}  // namespace

// A linear form that e cannot exceed: halving a non-negative difference cannot enlarge it.
Lin Abs::linUp(const IExpr* e, const State& s) {
  if (e->k == XK::Bin && e->ty->isInt() && e->op == Op::Add && e->ty->sgn) return sub(linUp(e->a, s), scale(linUp(e->b, s), -1));
  if (e->k == XK::Bin && e->ty->isInt() && e->op == Op::Div && e->ty->sgn) {
    Val n = evalQ(e->a, s), d = evalQ(e->b, s);
    if (n.k == Val::Int && d.k == Val::Int && !n.i.isBot() && n.i.lo >= 0 && d.i.lo >= 1) return lin(e->a, s);
  }
  return lin(e, s);
}

Lin Abs::linSub(const Lin& a, const Lin& b) { return sub(a, b); }

void Abs::linRange(const Lin& d, const State& s, i128& lo, i128& hi) {
  auto& inf = info[(size_t)curFn];
  lo = d.lo;
  hi = d.hi;
  for (auto& t : d.t) { IntVal q = iMul(rangeOf(t.first, s), IntVal::cst(t.second)); lo += q.lo; hi += q.hi; }
  auto one = [](i128 k) { return k == 1 || k == -1; };
  if (s.oct && d.t.size() >= 2 && d.t.size() <= 4)
    for (size_t i = 0; i < d.t.size(); i++)
      for (size_t j = i + 1; j < d.t.size(); j++) {
        auto x = inf.octOf.find(d.t[i].first), y = inf.octOf.find(d.t[j].first);
        if (x == inf.octOf.end() || y == inf.octOf.end() || !one(d.t[i].second) || !one(d.t[j].second)) continue;
        i128 rl = d.lo, rh = d.hi;
        for (size_t k = 0; k < d.t.size(); k++) if (k != i && k != j) { IntVal q = iMul(rangeOf(d.t[k].first, s), IntVal::cst(d.t[k].second)); rl += q.lo; rh += q.hi; }
        i64 u = s.oct->bound(x->second, (int)d.t[i].second, y->second, (int)d.t[j].second);
        i64 l = s.oct->bound(x->second, (int)-d.t[i].second, y->second, (int)-d.t[j].second);
        if (u != Octagon::INF) hi = std::min(hi, u + rh);
        if (l != Octagon::INF) lo = std::max(lo, -(i128)l + rl);
      }
  if (s.poly && !d.t.empty()) {
    Row row((size_t)s.poly->d + 1, 0);
    for (auto& t : d.t) {
      auto it = inf.polyOf.find(t.first);
      if (it == inf.polyOf.end() || t.second > BIG || t.second < -BIG) return;
      row[(size_t)it->second + 1] = t.second;
    }
    try {
      i128 n, den;
      if (s.poly->maxOf(row, n, den)) { i128 q = n / den; if (n < 0 && n % den) q--; hi = std::min(hi, q + d.hi); }
      for (auto& x : row) x = -x;
      if (s.poly->maxOf(row, n, den)) { i128 q = n / den; if (n < 0 && n % den) q--; lo = std::max(lo, -q + d.lo); }
    } catch (PolyOverflow&) {}
  }
}

// Constant lower bounds of the initialised-prefix ghosts survive the end of their frame.
void Abs::flushGhosts(State& s) {
  if (s.bot || !s.oct) return;
  auto& inf = info[(size_t)curFn];
  for (auto& [base, g] : inf.prefOf) {
    i64 l = s.oct->lower(g);
    ObjP o = s.get(base);
    if (!o || o->alive != 1 || o->summary || l <= 0) continue;
    i64 bytes = l > (1 << 28) ? (i64)(1 << 28) : l * inf.pack[(size_t)g].unit;
    if (bytes > o->prefix) s.edit(base).prefix = bytes;
  }
}

// The ghosts of functions further up the stack are dropped when the call returns, see callFunction.
void Abs::lowerPrefix(int base, i128 bytes, State& s) {
  if (!s.get(base)) return;
  Obj& o = s.edit(base);
  o.prefix = (i64)std::min<i128>(o.prefix, std::max<i128>(0, bytes));
  o.lowered = true;
  o.nulMax = -1;
  auto& inf = info[(size_t)curFn];
  auto it = inf.prefOf.find(base);
  if (it == inf.prefOf.end() || !s.oct) return;
  auto oc = std::make_shared<Octagon>(*s.oct);
  oc->forget(it->second);
  oc->setRange(it->second, 0, Octagon::INF);
  s.oct = oc;
}

bool Abs::uses(const IExpr* e, int var) {
  if (!e) return false;
  if (e->k == XK::AddrVar && e->var == var) return true;
  return uses(e->a, var) || uses(e->b, var);
}

IntVal Abs::rangeOf(int var, const State& s) {
  ObjP o = s.get(var);
  if (!o || o->alive == 0) return IntVal::ofType(P.var(var).ty);
  Val v = o->read(0, (int)P.var(var).ty->size * 8, P.var(var).ty, -1);
  return v.k == Val::Int && !v.i.isBot() ? v.i : IntVal::ofType(P.var(var).ty);
}

// An interval-linear form equal to e in every state of s in which e evaluates without error.
Lin Abs::lin(const IExpr* e, const State& s) {
  auto box = [&] {
    Lin r;
    Val v = evalQ(e, s);
    IntVal i = v.k == Val::Int && !v.i.isBot() ? v.i : (e->ty->isInt() ? IntVal::ofType(e->ty) : IntVal::range(0, 0));
    if (e->ty->isInt() == false) { r.lo = -((i128)1 << 80); r.hi = (i128)1 << 80; return r; }
    r.lo = i.lo;
    r.hi = i.hi;
    return r;
  };
  if (!e->ty->isInt()) return box();
  switch (e->k) {
    case XK::Const: { Lin r; r.lo = r.hi = e->iv; return r; }
    case XK::Load:
      if (e->a->k == XK::AddrVar && linVar(e->a->var)) {
        IntVal i = rangeOf(e->a->var, s);
        Lin r;
        if (i.isCst()) { r.lo = r.hi = i.lo; return r; }
        r.t.push_back({e->a->var, 1});
        return r;
      }
      return box();
    case XK::Cast: {
      if (!e->a->ty->isInt() || e->ty->k == TK::Bool) return box();
      Val v = evalQ(e->a, s);
      if (v.k != Val::Int || v.i.isBot() || !iFits(v.i, e->ty)) return box();
      return lin(e->a, s);
    }
    case XK::Un: {
      if (e->op != Op::Neg) return box();
      if (!e->ty->sgn) return box();
      return scale(lin(e->a, s), -1);
    }
    case XK::Bin: {
      if (e->op != Op::Add && e->op != Op::Sub && e->op != Op::Mul && e->op != Op::Shl) return box();
      if (!e->a->ty->isInt()) return box();
      if (!e->ty->sgn) {  // modular arithmetic is linear only without wraparound
        Val a = evalQ(e->a, s), b = evalQ(e->b, s);
        if (a.k != Val::Int || b.k != Val::Int || a.i.isBot() || b.i.isBot()) return box();
        IntVal q = e->op == Op::Add ? iAdd(a.i, b.i) : e->op == Op::Sub ? iSub(a.i, b.i) : e->op == Op::Mul ? iMul(a.i, b.i) : iShl(a.i, b.i);
        if (!iFits(q, e->ty)) return box();
      }
      if (e->op == Op::Shl) {
        Val b = evalQ(e->b, s);
        if (b.k != Val::Int || !b.i.isCst() || b.i.lo < 0 || b.i.lo > 30) return box();
        return scale(lin(e->a, s), (i128)1 << (int)b.i.lo);
      }
      Lin x = lin(e->a, s), y = lin(e->b, s);
      if (e->op == Op::Mul) {
        const Lin *k = nullptr, *o = nullptr;
        if (x.t.empty() && x.exact()) { k = &x; o = &y; } else if (y.t.empty() && y.exact()) { k = &y; o = &x; }
        if (!k || k->lo > ((i128)1 << 31) || k->lo < -((i128)1 << 31)) return box();
        Lin r = scale(*o, k->lo);
        return r;
      }
      Lin r = e->op == Op::Add ? sub(x, scale(y, -1)) : sub(x, y);
      if (r.t.size() > 6) return box();
      return r;
    }
    default: return box();
  }
}

void Abs::forgetRel(int var, State& s) {
  auto& inf = info[(size_t)curFn];
  auto it = inf.octOf.find(var);
  if (it != inf.octOf.end() && s.oct) {
    auto o = std::make_shared<Octagon>(*s.oct);
    o->forget(it->second);
    s.oct = o;
  }
  auto jt = inf.polyOf.find(var);
  if (jt != inf.polyOf.end() && s.poly) {
    auto p = std::make_shared<Poly>(*s.poly);
    try { p->forget(jt->second); s.poly = p; } catch (PolyOverflow&) { s.poly.reset(); }
  }
}

void Abs::syncRange(int var, State& s) {
  IntVal i = rangeOf(var, s);
  if (i.isBot() || i.lo < -BIG || i.hi > BIG) return;
  auto& inf = info[(size_t)curFn];
  auto it = inf.octOf.find(var);
  if (it != inf.octOf.end() && s.oct && (s.oct->upper(it->second) > (i64)i.hi || s.oct->lower(it->second) < (i64)i.lo)) {
    auto o = std::make_shared<Octagon>(*s.oct);
    o->setRange(it->second, (i64)i.lo, (i64)i.hi);
    s.oct = o;
  }
  auto jt = inf.polyOf.find(var);
  if (jt != inf.polyOf.end() && s.poly) {
    auto p = std::make_shared<Poly>(*s.poly);
    try {
      Row r((size_t)p->d + 1, 0), q = r;
      r[0] = -i.lo; r[(size_t)jt->second + 1] = 1;
      q[0] = i.hi; q[(size_t)jt->second + 1] = -1;
      const Type* ty = P.var(var).ty;
      if (i.lo > ty->minVal()) p->addConstraint(r, false);
      if (i.hi < ty->maxVal()) p->addConstraint(q, false);
      s.poly = p;
    } catch (PolyOverflow&) { s.poly.reset(); }
  }
}

// Relational effect of var := e, where L is the linear form of e before the store.
// The caller has not yet updated the cell of var.
void Abs::assignRel(int var, const Lin* L, const Val& v, State& s) {
  auto& inf = info[(size_t)curFn];
  auto it = inf.octOf.find(var);
  if (it != inf.octOf.end() && s.oct) {
    int x = it->second;
    auto o = std::make_shared<Octagon>(*s.oct);
    bool done = false;
    bool ok = L && L->lo > -BIG && L->hi < BIG;
    if (ok) {
      i128 self = 0;
      for (auto& t : L->t) if (t.first == var) self = t.second;
      if (self == 1) {
        // x := x + rest, with the rest taken as an interval
        i128 lo = L->lo, hi = L->hi;
        for (auto& t : L->t) if (t.first != var) {
          IntVal q = iMul(rangeOf(t.first, s), IntVal::cst(t.second));
          lo += q.lo; hi += q.hi;
        }
        if (lo > -BIG && hi < BIG) { o->assignShift(x, (i64)lo, (i64)hi); done = true; }
      } else if (self == 0) {
        if (L->t.size() == 1 && (L->t[0].second == 1 || L->t[0].second == -1) && inf.octOf.count(L->t[0].first) && L->exact()) {
          o->assignVar(x, (int)L->t[0].second, inf.octOf.at(L->t[0].first), (i64)L->lo);
          done = true;
        } else {
          o->forget(x);
          for (auto& t : L->t) {
            auto y = inf.octOf.find(t.first);
            if (y == inf.octOf.end() || (t.second != 1 && t.second != -1)) continue;
            i128 lo = L->lo, hi = L->hi;
            for (auto& u : L->t) if (u.first != t.first) {
              IntVal q = iMul(rangeOf(u.first, s), IntVal::cst(u.second));
              lo += q.lo; hi += q.hi;
            }
            if (lo <= -BIG || hi >= BIG) continue;
            o->add(x, 1, y->second, (int)-t.second, (i64)hi);
            o->add(x, -1, y->second, (int)t.second, (i64)-lo);
          }
          done = true;
        }
      }
    }
    if (!done) o->forget(x);
    if (v.k == Val::Int && !v.i.isBot() && v.i.lo > -BIG && v.i.hi < BIG) o->setRange(x, (i64)v.i.lo, (i64)v.i.hi);
    s.oct = o;
  }
  auto jt = inf.polyOf.find(var);
  if (jt != inf.polyOf.end() && s.poly) {
    auto p = std::make_shared<Poly>(*s.poly);
    try {
      bool done = false;
      if (L && L->exact() && L->lo > -BIG && L->hi < BIG) {
        Row r((size_t)p->d + 1, 0);
        r[0] = L->lo;
        bool all = true;
        for (auto& t : L->t) { auto q = inf.polyOf.find(t.first); if (q == inf.polyOf.end() || t.second > BIG || t.second < -BIG) { all = false; break; } r[(size_t)q->second + 1] = t.second; }
        if (all) { p->assign(jt->second, r); done = true; }
      }
      if (!done) p->forget(jt->second);
      if (plantedBug == 8 && done) { Row r((size_t)p->d + 1, 0); r[(size_t)jt->second + 1] = 1; p->addConstraint(r, false); }
      s.poly = p;
    } catch (PolyOverflow&) { s.poly.reset(); }
  }
}

// Adds the constraint l <= 0 (for the most favourable value of its interval constant).
void Abs::addLin(Lin l, State& s) {
  auto& inf = info[(size_t)curFn];
  if (l.lo <= -BIG || l.lo >= BIG) return;
  if (s.oct && !l.t.empty() && l.t.size() <= 2) {
    auto unit = [](i128 k) { return k == 1 || k == -1; };
    bool in = true;
    for (auto& t : l.t) in = in && inf.octOf.count(t.first) && unit(t.second);
    if (in) {
      for (auto& t : l.t) syncRange(t.first, s);
      auto o = std::make_shared<Octagon>(*s.oct);
      if (l.t.size() == 1) o->add(inf.octOf.at(l.t[0].first), (int)l.t[0].second, 0, 0, (i64)-l.lo);
      else o->add(inf.octOf.at(l.t[0].first), (int)l.t[0].second, inf.octOf.at(l.t[1].first), (int)l.t[1].second, (i64)-l.lo);
      s.oct = o;
      if (o->bottom) { s.kill(); return; }
    }
  }
  if (s.poly) {
    bool in = !l.t.empty();
    for (auto& t : l.t) in = in && inf.polyOf.count(t.first) && t.second < BIG && t.second > -BIG;
    if (in) {
      auto p = std::make_shared<Poly>(*s.poly);
      try {
        Row r((size_t)p->d + 1, 0);
        r[0] = -l.lo;
        for (auto& t : l.t) r[(size_t)inf.polyOf.at(t.first) + 1] = -t.second;
        p->addConstraint(r, false);
        if (p->bottom) { s.kill(); return; }
        s.poly = p;
      } catch (PolyOverflow&) { s.poly.reset(); }
    }
  }
}

// Carries bounds found by the relational domains back to the interval cells.
void Abs::reduceRel(State& s) {
  if (s.bot) return;
  auto& inf = info[(size_t)curFn];
  auto tighten = [&](int var, i128 lo, i128 hi) {
    ObjP o = s.get(var);
    if (!o || o->alive == 0 || o->cells.size() != 1) return;
    const Cell& c = o->cells[0];
    if (c.v.k != Val::Int || (c.v.i.lo >= lo && c.v.i.hi <= hi)) return;
    IntVal n = c.v.i.meet(IntVal::range(std::max(lo, c.v.i.lo), std::min(hi, c.v.i.hi)));
    if (n.isBot()) { if (!c.v.undef) s.kill(); return; }
    Obj& w = s.edit(var);
    w.cells[0].v.i = n;
  };
  if (s.oct) {
    if (s.oct->bottom) { s.kill(); return; }
    auto oc = s.oct;
    for (auto& [v, x] : inf.octOf) {
      i64 u = oc->upper(x), l = oc->lower(x);
      tighten(v, l == -Octagon::INF ? -((i128)1 << 90) : (i128)l, u == Octagon::INF ? (i128)1 << 90 : (i128)u);
      if (s.bot) return;
    }
  }
  if (s.poly) {
    if (s.poly->bottom) { s.kill(); return; }
    auto po = s.poly;
    try {
      for (auto& [v, x] : inf.polyOf) {
        Row r((size_t)po->d + 1, 0);
        i128 n, d, lo = -((i128)1 << 90), hi = (i128)1 << 90;
        r[(size_t)x + 1] = 1;
        if (po->maxOf(r, n, d)) { hi = n / d; if (n < 0 && n % d) hi--; }
        r[(size_t)x + 1] = -1;
        if (po->maxOf(r, n, d)) { i128 q = n / d; if (n < 0 && n % d) q--; lo = -q; }
        tighten(v, lo, hi);
        if (s.bot) return;
      }
    } catch (PolyOverflow&) { s.poly.reset(); }
  }
}

// addr denotes base + unit * (linear form).
bool Abs::ghostIndex(const IExpr* addr, int base, i64 unit, const State& s, Lin& l) {
  auto plain = [&](const IExpr* e) {  // e is exactly the start of base
    Val v = evalQ(e, s);
    return v.k == Val::Ptr && !v.any && v.t.size() == 1 && v.t[0].base == base && v.t[0].off.isCst() && v.t[0].off.lo == 0;
  };
  if (addr->k == XK::Cast) return ghostIndex(addr->a, base, unit, s, l);
  if (addr->k == XK::PtrAdd && addr->b && addr->scale == unit && addr->iv == 0 && plain(addr->a)) { l = lin(addr->b, s); return true; }
  Val v = evalQ(addr, s);
  if (v.k == Val::Ptr && !v.any && v.t.size() == 1 && v.t[0].base == base && v.t[0].off.isCst() && v.t[0].off.lo % unit == 0) {
    l = Lin();
    l.lo = l.hi = v.t[0].off.lo / unit;
    return true;
  }
  return false;
}

bool Abs::proveLess(const Lin& l, int g, i128 slack, const State& s) {
  auto& inf = info[(size_t)curFn];
  if (!s.oct || s.oct->bottom) return false;
  i64 gl = s.oct->lower(g);
  // through the variable
  if (l.t.size() == 1 && l.t[0].second == 1 && inf.octOf.count(l.t[0].first)) {
    i64 b = s.oct->bound(inf.octOf.at(l.t[0].first), 1, g, -1);  // x - ghost <= b
    if (b != Octagon::INF && (i128)b + l.hi + slack <= 0) return true;
  }
  if (gl == -Octagon::INF) return false;
  i128 hi = l.hi;
  for (auto& t : l.t) hi += iMul(rangeOf(t.first, s), IntVal::cst(t.second)).hi;
  return hi + slack <= gl;
}

// --- backward refinement --------------------------------------------------------

// Narrows s so that e can only take values of v.
void Abs::refine(const IExpr* e, const Val& v, State& s) {
  if (s.bot) return;
  switch (e->k) {
    case XK::Load: {
      if (e->bfOff >= 0) return;
      int base;
      i64 off;
      if (e->a->k == XK::AddrVar) { base = e->a->var; off = (i64)e->a->iv; }
      else {
        Val a = evalQ(e->a, s);
        if (a.k != Val::Ptr || a.any || a.null || a.t.size() != 1 || !a.t[0].off.isCst()) return;
        base = a.t[0].base;
        off = (i64)a.t[0].off.lo;
      }
      ObjP o = s.get(base);
      if (!o || o->alive == 0 || o->summary || o->stride > 0) return;
      int w = (int)e->ty->size * 8;
      for (size_t k = 0; k < o->cells.size(); k++) {
        const Cell& c = o->cells[k];
        if (c.off != off * 8 || c.w != w) continue;
        if (c.v.k != v.k) return;
        if (c.ty->isInt() && (c.ty->sgn != e->ty->sgn || (c.ty->k == TK::Bool) != (e->ty->k == TK::Bool))) return;
        Val n = c.v.meet(v);
        n.undef = c.v.undef;
        n.taint = c.v.taint;
        if (n.noValue() && !n.undef) { s.kill(); return; }
        if (c.v.leq(n)) return;
        s.edit(base).cells[k].v = n;
        if (n.k == Val::Ptr && n.null && n.t.empty() && !n.any && !n.undef && base < nv && P.isReg(base)) guardNull(base, s);
        if (base < nv && linVar(base) && info[(size_t)curFn].octOf.count(base)) { syncRange(base, s); if (s.oct && s.oct->bottom) s.kill(); }
        return;
      }
      return;
    }
    case XK::Cast: {
      if (e->ty->isPtr() && e->a->ty->isPtr()) { refine(e->a, v, s); return; }
      if (!e->ty->isInt() || !e->a->ty->isInt() || e->ty->k == TK::Bool || v.k != Val::Int) return;
      Val a = evalQ(e->a, s);
      if (a.k == Val::Int && iFits(a.i, e->ty)) refine(e->a, v, s);
      return;
    }
    case XK::Un:
      if (e->op == Op::Neg && e->ty->isInt() && e->ty->sgn && v.k == Val::Int) refine(e->a, Val::ofInt(iNeg(v.i)), s);
      return;
    case XK::PtrAdd: {
      if (v.k != Val::Ptr || v.any) return;
      Val a = evalQ(e->a, s);
      if (a.k != Val::Ptr || a.any) return;
      if (!v.null && a.null) {
        Val n = a;
        n.null = false;
        if (n.noValue()) return;
        refine(e->a, n, s);
        if (s.bot) return;
      }
      if (e->b && a.t.size() == 1 && a.t[0].off.isCst() && v.t.size() == 1 && v.t[0].base == a.t[0].base && e->scale > 0 && !a.null) {
        i128 c = a.t[0].off.lo + e->iv;
        i128 lo = v.t[0].off.lo - c, hi = v.t[0].off.hi - c;
        auto fl = [&](i128 x) { return x >= 0 ? x / e->scale : -((-x + e->scale - 1) / e->scale); };
        IntVal r = IntVal::range(-fl(-lo), fl(hi));
        if (!r.isBot()) refine(e->b, Val::ofInt(r), s);
      }
      return;
    }
    case XK::Bin: {
      if (v.k != Val::Int || !e->ty->isInt() || !e->a->ty->isInt()) return;
      if (e->op != Op::Add && e->op != Op::Sub && e->op != Op::Mul) return;
      Val a = evalQ(e->a, s), b = evalQ(e->b, s);
      if (a.k != Val::Int || b.k != Val::Int || a.i.isBot() || b.i.isBot()) return;
      IntVal q = e->op == Op::Add ? iAdd(a.i, b.i) : e->op == Op::Sub ? iSub(a.i, b.i) : iMul(a.i, b.i);
      if (!e->ty->sgn && !iFits(q, e->ty)) return;
      if (e->op == Op::Mul) {
        auto inv = [&](const IExpr* x, i128 k) {
          if (k == 0 || k < -((i128)1 << 40) || k > ((i128)1 << 40)) return;
          IntVal i = v.i;
          if (k < 0) { i = iNeg(i); k = -k; }
          auto fl = [&](i128 y) { return y >= 0 ? y / k : -((-y + k - 1) / k); };
          IntVal r = IntVal::range(-fl(-i.lo), fl(i.hi));
          if (r.isBot()) s.kill(); else refine(x, Val::ofInt(r), s);
        };
        if (b.i.isCst()) inv(e->a, b.i.lo); else if (a.i.isCst()) inv(e->b, a.i.lo);
        return;
      }
      IntVal na = e->op == Op::Add ? iSub(v.i, b.i) : iAdd(v.i, b.i);
      IntVal nb = e->op == Op::Add ? iSub(v.i, a.i) : iSub(a.i, v.i);
      refine(e->a, Val::ofInt(a.i.meet(na)), s);
      if (!s.bot) refine(e->b, Val::ofInt(b.i.meet(nb)), s);
      return;
    }
    default: return;
  }
}

void Abs::assumeCmp(Op op, const IExpr* a, const IExpr* b, State& s) {
  Val x = evalQ(a, s), y = evalQ(b, s);
  if (x.noValue() || y.noValue()) { s.kill(); return; }
  if (a->ty->isPtr()) {
    if (x.k != Val::Ptr || y.k != Val::Ptr || x.any || y.any) {
      bool yn = y.k == Val::Ptr && y.null && y.t.empty() && !y.any;
      if (yn && x.k == Val::Ptr && op == Op::Ne) { x.null = false; refine(a, x, s); }
      return;
    }
    if (op == Op::Eq) {
      Val m = x.meet(y);
      if (m.noValue()) { s.kill(); return; }
      refine(a, m, s);
      if (!s.bot) refine(b, m, s);
    } else if (op == Op::Ne) {
      if (y.null && y.t.empty()) { x.null = false; if (x.noValue()) { s.kill(); return; } refine(a, x, s); }
      else if (x.null && x.t.empty()) { y.null = false; if (y.noValue()) { s.kill(); return; } refine(b, y, s); }
      else if (x.t.size() == 1 && y.t.size() == 1 && !x.null && !y.null && x.t[0].base == y.t[0].base) {
        ObjP o = s.get(x.t[0].base);
        if (o && !o->summary) { iAssume(Op::Ne, x.t[0].off, y.t[0].off); if (x.t[0].off.isBot()) { s.kill(); return; } refine(a, x, s); if (!s.bot) refine(b, y, s); }
      }
    } else if (x.t.size() == 1 && y.t.size() == 1 && !x.null && !y.null && x.t[0].base == y.t[0].base) {
      iAssume(op, x.t[0].off, y.t[0].off);
      if (x.t[0].off.isBot()) { s.kill(); return; }
      refine(a, x, s);
      if (!s.bot) refine(b, y, s);
    }
    return;
  }
  if (a->ty->k == TK::Float) {
    fAssume(op, x.f, y.f);
    if (op != Op::Ne && x.f.isBot()) { s.kill(); return; }
    refine(a, x, s);
    if (!s.bot) refine(b, y, s);
    return;
  }
  if (x.k != Val::Int || y.k != Val::Int) return;
  iAssume(op, x.i, y.i);
  if (x.i.isBot()) { s.kill(); return; }
  refine(a, x, s);
  if (s.bot) return;
  refine(b, y, s);
  if (s.bot) return;
  if (s.oct || s.poly) {
    Lin l = sub(lin(a, s), lin(b, s));
    i128 lo, hi;
    linRange(l, s, lo, hi);
    bool no = false;
    switch (op) {
      case Op::Lt: no = lo >= 0; break;
      case Op::Le: no = lo > 0; break;
      case Op::Gt: no = hi <= 0; break;
      case Op::Ge: no = hi < 0; break;
      case Op::Eq: no = lo > 0 || hi < 0; break;
      default: no = lo == 0 && hi == 0;
    }
    if (no) { s.kill(); return; }
    switch (op) {
      case Op::Lt: { Lin q = l; q.lo += 1; addLin(q, s); break; }
      case Op::Le: addLin(l, s); break;
      case Op::Gt: { Lin q = scale(l, -1); q.lo += 1; addLin(q, s); break; }
      case Op::Ge: addLin(scale(l, -1), s); break;
      case Op::Eq: addLin(l, s); if (!s.bot) addLin(scale(l, -1), s); break;
      case Op::Ne: {
        // Useful only when zero is the end of the range of a - b.
        if (hi == 0) { Lin q = l; q.lo += 1; addLin(q, s); }
        if (!s.bot && lo == 0) { Lin q = scale(l, -1); q.lo += 1; addLin(q, s); }
        break;
      }
      default: break;
    }
    reduceRel(s);
  }
}

void Abs::assume(const IExpr* e, bool truth, State& s, int depth) {
  if (s.bot || depth > 12) return;
  if (e->k == XK::Cast && (e->ty->isInt() || e->ty->isPtr()) && (e->a->ty->isInt() || e->a->ty->isPtr()) && e->a->ty->isInt() == e->ty->isInt()) {
    Val v = evalQ(e->a, s);
    if (e->ty->k == TK::Bool || e->ty->isPtr() || (v.k == Val::Int && iFits(v.i, e->ty))) { assume(e->a, truth, s, depth + 1); return; }
  }
  if (e->k == XK::Bin && e->op >= Op::Lt && e->op <= Op::Ne) {
    // (c != 0) and (c == 0) around another condition
    if ((e->op == Op::Eq || e->op == Op::Ne) && e->b->k == XK::Const && e->b->iv == 0 && e->a->ty->isInt() && (e->a->k == XK::Bin || e->a->k == XK::Cast || e->a->k == XK::Load))
      assume(e->a, (e->op == Op::Ne) == truth, s, depth + 1);
    if (s.bot) return;
    Op op = truth ? e->op : negOp(e->op);
    if (e->a->ty->k == TK::Float && !truth) {
      Val x = evalQ(e->a, s), y = evalQ(e->b, s);
      if (e->op == Op::Ne) op = Op::Eq;       // !(a != b) excludes NaN
      else if (x.f.nan || y.f.nan) return;    // the negation of < also holds for NaN
    }
    assumeCmp(op, e->a, e->b, s);
    return;
  }
  Val v = evalQ(e, s);
  if (v.noValue()) { s.kill(); return; }
  if (v.k == Val::Int) {
    IntVal i = v.i;
    if (truth) { IntVal z = IntVal::cst(0); iAssume(Op::Ne, i, z); }
    else i = i.meet(IntVal::cst(0));
    if (i.isBot()) { s.kill(); return; }
    if (e->k == XK::Bin && !truth && e->op == Op::Or) { assume(e->a, false, s, depth + 1); assume(e->b, false, s, depth + 1); return; }
    refine(e, Val::ofInt(i), s);
    if (s.bot) return;
    if (e->k == XK::Load && e->a->k == XK::AddrVar) {
      std::vector<Sym> sy = s.sym;
      for (auto& q : sy) if (q.var == e->a->var) assume(q.e, truth, s, depth + 1);
    }
    reduceRel(s);
  } else if (v.k == Val::Ptr) {
    if (truth) { v.null = false; if (v.noValue()) { s.kill(); return; } refine(e, v, s); }
    else if (!v.null && !v.any) s.kill();
    else if (!v.any) refine(e, Val::nullPtr(), s);
  } else if (v.k == Val::Flt) {
    FloatVal z = FloatVal::range(0, 0);
    if (!truth) { v.f = v.f.meet(z); v.f.nan = false; if (v.f.isBot()) { s.kill(); return; } refine(e, v, s); }
    else if (fCmp(Op::Eq, v.f, z) == 1) s.kill();
  }
}

}  // namespace ws
