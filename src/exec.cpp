// Statement transfer functions, object lifetimes and the heap.
#include <algorithm>
#include "analyzer.hpp"

namespace ws {

static bool regPure(const Program& P, const IExpr* e, int& size) {
  if (!e) return true;
  if (++size > 24) return false;
  if (e->k == XK::Load && !(e->a->k == XK::AddrVar && P.isReg(e->a->var))) return false;
  if (e->k == XK::Load) return true;
  if (e->k == XK::AddrVar || e->k == XK::FuncAddr) return true;
  return regPure(P, e->a, size) && regPure(P, e->b, size);
}
static bool hasDiv(const IExpr* e) { return e && ((e->k == XK::Bin && e->op == Op::Div) || hasDiv(e->a) || hasDiv(e->b)); }
static bool interesting(const IExpr* e) {
  if (!e) return false;
  if (e->k == XK::Bin && e->op >= Op::Lt) return true;
  return interesting(e->a) || interesting(e->b);
}

void Abs::setReg(int var, const Val& v, const IExpr* e, State& s) {
  Type* ty = P.var(var).ty;
  bool half = false;
  Lin U;
  if (linVar(var) && (s.oct || s.poly)) {
    auto& inf = info[(size_t)curFn];
    if (inf.octOf.count(var) || inf.polyOf.count(var)) {
      if (e && e->ty->isInt()) {
        Lin L = lin(e, s);
        half = !plainIntervals && hasDiv(e) && !uses(e, var);
        if (half) U = linUp(e, s);
        assignRel(var, &L, v, s);
      }
      else assignRel(var, nullptr, v, s);
    }
  }
  if (!s.sym.empty()) s.dropSym(var, uses);
  // A copy of a guarded pointer guards the same object.
  const IExpr* src = e;
  while (src && src->k == XK::Cast) src = src->a;
  std::vector<std::pair<int, int>> ng;
  if (ty->isPtr() && src && src->k == XK::Load && src->a->k == XK::AddrVar && src->a->var != var)
    for (auto& g : s.guards) if (g.first == src->a->var) ng.push_back({var, g.second});
  if (!s.guards.empty()) dropGuards(var, -1, s);
  s.guards.insert(s.guards.end(), ng.begin(), ng.end());
  auto o = std::make_shared<Obj>();
  o->size = IntVal::cst(ty->size);
  o->cells.push_back({0, (int)ty->size * 8, ty, v});
  s.set(var, o);
  int n = 0;
  if (opt.symbolic && e && e->ty->isInt() && interesting(e) && regPure(P, e, n) && !uses(e, var) && s.sym.size() < 12) s.sym.push_back({var, e});
  if (half) {
    Lin x;
    x.t.push_back({var, 1});
    addLin(linSub(x, U), s);
    if (!s.bot) reduceRel(s);
  }
  if (s.oct && s.oct->bottom) s.kill();
}

void Abs::dropGuards(int var, int base, State& s) {
  s.guards.erase(std::remove_if(s.guards.begin(), s.guards.end(), [&](auto& g) { return g.first == var || g.second == base; }), s.guards.end());
}

// var is known to be NULL: the allocation it guards failed, so its object never existed.
void Abs::guardNull(int var, State& s) {
  if (s.bot) return;
  std::vector<int> gone;
  for (auto& g : s.guards) if (g.first == var) gone.push_back(g.second);
  for (int b : gone) { s.set(b, nullptr); dropGuards(-1, b, s); }
}

Obj Abs::freshObj(int var) const {
  Obj o;
  Type* ty = P.var(var).ty;
  o.size = IntVal::cst(ty->size);
  o.dflt = 1;
  if (ty->k == TK::Array && ty->elem->size > 0) {
    i64 leaves = ty->size / std::max<i64>(1, [&] { Type* t = ty; while (t->k == TK::Array) t = t->elem; return t->size; }());
    if (leaves > 64 || (ty->elem->k == TK::Struct && ty->size > 1024)) o.stride = ty->elem->size;
  }
  return o;
}

void Abs::beginVar(int var, State& s) {
  Func const& F = P.funcs[(size_t)(P.var(var).owner >= 0 ? P.var(var).owner : curFn)];
  auto& inf = info[(size_t)curFn];
  if (F.recursive && !P.isReg(var)) {
    ObjP old = s.get(var);
    if (old && old->alive != 0) {
      Obj& o = s.edit(var);
      o.summary = true;
      o.dflt |= 1;
      o.prefix = 0;
      o.nulMax = -1;
      for (auto& c : o.cells) c.v.undef = true;
      auto it = inf.prefOf.find(var);
      if (it != inf.prefOf.end() && s.oct) { auto oc = std::make_shared<Octagon>(*s.oct); oc->forget(it->second); s.oct = oc; }
      return;
    }
  }
  s.set(var, std::make_shared<Obj>(freshObj(var)));
  if (!s.sym.empty()) s.dropSym(var, uses);
  forgetRel(var, s);
  auto it = inf.prefOf.find(var);
  if (it != inf.prefOf.end() && s.oct) {
    auto oc = std::make_shared<Octagon>(*s.oct);
    oc->forget(it->second);
    oc->setRange(it->second, 0, 0);
    s.oct = oc;
  }
}

void Abs::endBase(int b, State& s) {
  ObjP o = s.get(b);
  if (!o) return;
  if (o->summary) { s.edit(b).alive = 2; return; }
  if (b < nv && P.isReg(b)) { s.set(b, nullptr); return; }
  Obj d;
  d.alive = 0;
  d.size = o->size;
  s.set(b, std::make_shared<Obj>(d));
  // The variable may start a new life later; old pointers must not come back to life with it.
  renameBase(b, deadBase(), s);
}

// Every pointer to `from` becomes a pointer to `to`.
void Abs::renameBase(int from, int to, State& s) {
  auto fix = [&](Val& v) {
    if (v.k != Val::Ptr) return false;
    for (size_t i = 0; i < v.t.size(); i++) if (v.t[i].base == from) {
      IntVal off = v.t[i].off;
      v.t.erase(v.t.begin() + (long)i);
      Val q = Val::ptr(to, off);
      q.null = v.null; q.any = v.any; q.undef = v.undef; q.taint = v.taint;
      Val r = v.noValue() ? q : v.join(q);
      v = r;
      return true;
    }
    return false;
  };
  for (size_t c = 0; c < s.mem.size(); c++) {
    if (!s.mem[c]) continue;
    for (int k = 0; k < CHUNK; k++) {
      ObjP o = (*s.mem[c])[(size_t)k];
      if (!o) continue;
      bool hit = false;
      for (auto& x : o->cells) if (x.v.k == Val::Ptr) for (auto& t : x.v.t) hit |= t.base == from;
      if (!hit) continue;
      Obj& w = s.edit((int)c * CHUNK + k);
      for (auto& x : w.cells) fix(x.v);
    }
  }
}

int Abs::allocHeap(int site, const IntVal& size, uint8_t dflt, const IExpr* sizeE, State& s) {
  int r = siteBase.at(site), old = r + 1;
  ObjP cur = s.get(r);
  dropGuards(-1, r, s);
  if (cur) {
    renameBase(r, old, s);
    cur = s.get(r);
    auto q = std::make_shared<Obj>(*cur);
    q->summary = true;
    q->prefix = 0;
    ObjP prev = s.get(old);
    if (prev) {
      auto j = std::make_shared<Obj>(*joinObj(prev, q, nullptr));
      j->summary = true;
      s.set(old, j);
    } else s.set(old, q);
  }
  Obj o;
  o.size = size.meet(IntVal::range(0, (i128)1 << 62));
  o.dflt = dflt;
  i64 el = siteElem.count(site) ? siteElem.at(site) : 0;
  if (el > 0 && size.hi > 256) o.stride = el;
  if (dflt == 2) { o.prefix = (i64)std::min<i128>(size.lo, 1 << 30); o.nulMax = size.lo > 0 ? 0 : -1; }
  s.set(r, std::make_shared<Obj>(o));
  auto& inf = info[(size_t)curFn];
  if (s.oct && (inf.prefOf.count(r) || inf.sizeOf.count(r))) {
    auto oc = std::make_shared<Octagon>(*s.oct);
    if (inf.prefOf.count(r)) { int g = inf.prefOf.at(r); oc->forget(g); oc->setRange(g, 0, 0); }
    if (inf.sizeOf.count(r)) {
      int g = inf.sizeOf.at(r);
      i64 u = inf.pack[(size_t)g].unit;
      oc->forget(g);
      // The ghost counts whole elements: size = unit * count + (less than a unit).
      if (size.lo < ((i128)1 << 60)) oc->setRange(g, (i64)(size.lo / u), size.hi < ((i128)1 << 60) ? (i64)(size.hi / u) : Octagon::INF);
      if (sizeE) {
        Lin L = lin(sizeE, s);
        if (L.exact() && L.t.size() == 1 && L.t[0].second == u && L.lo % u == 0 && L.lo >= 0 && L.lo < ((i128)1 << 40) && inf.octOf.count(L.t[0].first)) {
          int x = inf.octOf.at(L.t[0].first);
          oc->add(g, 1, x, -1, (i64)(L.lo / u));
          oc->add(g, -1, x, 1, (i64)-(L.lo / u));
        }
      }
    }
    s.oct = oc;
  }
  return r;
}

void Abs::freePtr(const Val& v, int id, Loc l, State& s) {
  if (v.k != Val::Ptr) return;
  bool bad = false, dbl = false, dead2 = false;
  std::vector<Tgt> ok;
  for (auto& t : v.t) {
    if (t.base < nv + nf || t.base == deadBase()) { bad = true; continue; }  // never on the heap, even after its life
    ObjP o = s.get(t.base);
    if (!o || o->alive == 0) { dbl = true; continue; }
    if (o->alive == 2) dead2 = true;
    if (!t.off.contains(0)) { bad = true; continue; }
    if (!t.off.isCst()) bad = true;
    ok.push_back(t);
  }
  bool none = ok.empty() && !v.null && !v.any;
  chk(AK::InvalidFree, id, l, !bad && !v.any ? 1 : none && !dbl && !dead2 ? 0 : -1, s, "the pointer may not come from malloc");
  chk(AK::DoubleFree, id, l, !dbl && !dead2 ? 1 : none && !bad ? 0 : -1, s, "the object may already be freed");
  if (none) { s.kill(); return; }
  for (auto& t : ok) {
    ObjP o = s.get(t.base);
    bool strong = ok.size() == 1 && !v.null && !v.any && !o->summary;
    Obj& w = s.edit(t.base);
    if (strong) { w.alive = 0; w.cells.clear(); }
    else w.alive = 2;
  }
  if (v.any) {
    for (size_t k = 0; k < baseSite.size(); k++) {
      int b = nv + nf + (int)k;
      ObjP o = s.get(b);
      if (o && o->alive == 1) s.edit(b).alive = 2;
    }
  }
}

namespace {
struct Leaf { i64 off; Type* ty; int bfOff, bfW; };
bool leaves(Type* t, i64 off, std::vector<Leaf>& out) {
  if (out.size() > 128) return false;
  if (t->isScalar()) { out.push_back({off, t, -1, 0}); return true; }
  if (t->k == TK::Array) {
    for (i64 i = 0; i < t->count; i++) if (!leaves(t->elem, off + i * t->elem->size, out)) return false;
    return true;
  }
  if (t->rec->isUnion) return false;
  for (auto& f : t->rec->fields) {
    if (f.bfOff >= 0) out.push_back({off + f.off, f.ty, f.bfOff, f.bfW});
    else if (!leaves(f.ty, off + f.off, out)) return false;
  }
  return true;
}
}  // namespace

void Abs::copyObj(const Acc& d, const Acc& src, i64 size, Type* ty, State& s) {
  if (d.any) havocAll(s);
  if (d.t.empty()) return;
  ObjP so = src.t.size() == 1 && !src.any ? s.get(src.t[0].base) : nullptr;
  ObjP dob = d.t.size() == 1 ? s.get(d.t[0].base) : nullptr;
  bool constSrc = so && src.t[0].off.isCst() && so->stride == 0;
  bool strongDst = dob && !d.any && d.t[0].off.isCst() && dob->stride == 0 && !dob->summary;
  if (constSrc && strongDst) {
    Obj from = *so;
    i64 sb = (i64)src.t[0].off.lo * 8, db = (i64)d.t[0].off.lo * 8, n = size * 8;
    for (bool ch = true; ch;) {
      ch = false;
      for (auto& c : from.cells) if ((c.off < sb && c.off + c.w > sb) || (c.off < sb + n && c.off + c.w > sb + n)) { from.explode(c.off / 8 * 8, 8); ch = true; break; }
    }
    std::vector<Cell> ins;
    for (auto& c : from.cells) if (c.off >= sb && c.off + c.w <= sb + n) ins.push_back({c.off - sb, c.w, c.ty, c.v});
    Obj& o = s.edit(d.t[0].base);
    if (from.dflt != o.dflt) {
      // Gaps mean "default contents of the source"; spell them out.
      std::vector<Leaf> lv;
      bool typed = ty && leaves(ty, 0, lv);
      std::vector<Cell> gap;
      auto covered = [&](i64 a, i64 b, const std::vector<Cell>& v) { for (auto& c : v) if (c.off < b && c.off + c.w > a) return true; return false; };
      if (typed) for (auto& q : lv) {
        i64 a = q.off * 8 + (q.bfOff >= 0 ? q.bfOff : 0);
        int w = q.bfOff >= 0 ? q.bfW : (int)q.ty->size * 8;
        if (!covered(a, a + w, ins)) gap.push_back({a, w, q.ty, from.read(sb + a, w, q.ty, q.bfOff >= 0 ? q.bfW : -1)});
      }
      ins.insert(ins.end(), gap.begin(), gap.end());
      if (size <= 512) {
        std::vector<bool> cov((size_t)n, false);
        for (auto& c : ins) for (i64 k = 0; k < c.w; k++) cov[(size_t)(c.off + k)] = true;
        std::vector<Cell> more;
        static Type byteT = [] { Type x; x.k = TK::Int; x.size = 1; return x; }();
        for (i64 b = 0; b < n;) {
          if (cov[(size_t)b]) { b++; continue; }
          i64 e = b;
          while (e < n && e < b / 8 * 8 + 8 && !cov[(size_t)e]) e++;
          Val v = e - b == 8 ? from.read(sb + b, 8, &byteT, -1) : topOf(&byteT);
          if (e - b != 8) v.undef = from.dflt & 1;
          more.push_back({b, (int)(e - b), &byteT, v});
          b = e;
        }
        ins.insert(ins.end(), more.begin(), more.end());
      } else o.dflt |= from.dflt;
    }
    for (bool ch = true; ch;) {
      ch = false;
      for (auto& c : o.cells) if ((c.off < db && c.off + c.w > db) || (c.off < db + n && c.off + c.w > db + n)) { o.explode(c.off / 8 * 8, 8); ch = true; break; }
    }
    std::vector<Cell> out;
    for (auto& c : o.cells) if (c.off + c.w <= db || c.off >= db + n) out.push_back(c);
    bool undef = from.dflt & 1;
    for (auto& c : ins) { c.off += db; undef |= c.v.undef; out.push_back(c); }
    std::sort(out.begin(), out.end(), [](const Cell& a, const Cell& b) { return a.off < b.off; });
    o.cells = out;
    if (o.nulMax >= d.t[0].off.lo) o.nulMax = -1;
    if (undef) lowerPrefix(d.t[0].base, d.t[0].off.lo, s);
    if (db == 0 && sb == 0 && so->nulMax >= 0 && so->nulMax < size) s.edit(d.t[0].base).nulMax = so->nulMax;
    return;
  }
  std::vector<Leaf> lv;
  if (ty && leaves(ty, 0, lv)) {
    std::vector<Val> vals;
    for (auto& q : lv) {
      Acc a = src;
      for (auto& t : a.t) t.off = iAdd(t.off, IntVal::cst(q.off));
      vals.push_back(loadFrom(a, nullptr, q.ty, q.bfOff, q.bfW, s));
    }
    for (size_t k = 0; k < lv.size(); k++) {
      Acc a = d;
      a.any = false;
      for (auto& t : a.t) t.off = iAdd(t.off, IntVal::cst(lv[k].off));
      storeTo(a, nullptr, lv[k].ty, lv[k].bfOff, lv[k].bfW, vals[k], s);
    }
    // Padding travels with the copy although no field describes it.
    i64 bits = 0;
    for (auto& q : lv) bits += q.bfOff >= 0 ? q.bfW : q.ty->size * 8;
    if (bits < size * 8) for (auto& t : d.t) if (s.get(t.base)) {
      Obj& o = s.edit(t.base);
      o.dflt |= 5;
      i128 period = o.stride > 0 && t.off.m % o.stride == 0 ? (i128)o.stride : t.off.isCst() ? (i128)1 << 40 : t.off.m;
      for (auto& c : o.cells) {
        bool field = false;
        i128 rel = c.off - t.off.lo * 8;
        if (period >= size) rel = ((rel % (period * 8)) + period * 8) % (period * 8);
        else rel = -1;
        for (auto& q : lv) { i64 at = q.off * 8 + (q.bfOff >= 0 ? q.bfOff : 0); field |= rel == at; }
        if (!field && rel < size * 8) { c.v = c.v.k == Val::None ? topOf(c.ty) : topOf(c.ty, c.w == c.ty->size * 8 ? -1 : c.w); c.v.undef = true; }
      }
    }
    bool und = bits < size * 8;
    for (auto& v : vals) und |= v.undef;
    if (und) for (auto& t : d.t) lowerPrefix(t.base, t.off.lo, s);
    return;
  }
  bool undef = false, taint = false;
  for (auto& t : src.t) if (ObjP o = s.get(t.base)) { undef |= (o->dflt & 1) && o->prefix < t.off.hi + size; for (auto& c : o->cells) { undef |= c.v.undef; taint |= c.v.taint; } }
  for (auto& t : d.t) {
    i64 lo = (i64)std::max<i128>(t.off.lo, 0), hi = (i64)std::min<i128>(t.off.hi + size, (i128)1 << 40);
    weakRegion(t.base, lo, hi, s);
    Obj& o = s.edit(t.base);
    if (undef) { o.dflt |= 1; for (auto& c : o.cells) c.v.undef = true; }
    if (taint) for (auto& c : o.cells) c.v.taint = true;
    if (undef) lowerPrefix(t.base, lo, s);
  }
}

void Abs::exec(const Instr& i, State& s) {
  if (s.bot) return;
  transfers++;
  curCond = i.src ? i.src : nullptr;
  switch (i.k) {
    case IK::Store: {
      Val v = eval(i.src, s);
      if (v.isBot() || v.noValue() || s.bot) { s.kill(); return; }
      if (i.dst->k == XK::AddrVar && i.dst->iv == 0 && P.isReg(i.dst->var) && i.bfOff < 0) { setReg(i.dst->var, v, i.src, s); return; }
      Val a = eval(i.dst, s);
      if (a.noValue() || s.bot) { s.kill(); return; }
      curCond = i.dst;
      Acc acc = access(i.dst, a, i.ty->size, i.ty->align, true, i.id, i.loc, s);
      if (s.bot) return;
      if (acc.t.empty() && !acc.any) { s.kill(); return; }
      storeTo(acc, i.dst, i.ty, i.bfOff, i.bfW, v, s);
      if (s.oct && s.oct->bottom) s.kill();
      return;
    }
    case IK::Copy: {
      Val a = eval(i.src, s);
      if (a.noValue()) { s.kill(); return; }
      Acc sa = access(i.src, a, i.ty->size, i.ty->align, false, i.id, i.loc, s);
      if (s.bot || (sa.t.empty() && !sa.any)) { s.kill(); return; }
      Val d = eval(i.dst, s);
      if (d.noValue()) { s.kill(); return; }
      Acc da = access(i.dst, d, i.ty->size, i.ty->align, true, i.id + 1000000000, i.loc, s);
      if (s.bot || (da.t.empty() && !da.any)) { s.kill(); return; }
      copyObj(da, sa, i.ty->size, i.ty, s);
      return;
    }
    case IK::Begin: beginVar(i.var, s); return;
    case IK::End: endBase(i.var, s); return;
    case IK::Zero: {
      Obj& o = s.edit(i.var);
      if (o.summary) { for (auto& c : o.cells) { bool u = c.v.undef; c.v = c.v.join(zeroOf(c.ty)); c.v.undef = u; } o.dflt |= 2; return; }
      o.cells.clear();
      o.dflt = 2;
      o.prefix = (i64)o.size.lo;
      o.nulMax = 0;
      return;
    }
    case IK::Check: {
      Val v = eval(i.src, s);
      if (v.noValue()) { s.kill(); return; }
      State t = s;
      assume(i.src, false, t);
      State q = s;
      assume(i.src, true, q);
      chk(AK::Assertion, i.id, i.loc, t.bot ? 1 : q.bot ? 0 : -1, s, "cannot prove " + dumpExpr(P, i.src));
      bool m = s.must;
      s = q;
      if (!s.bot) s.must = m;
      return;
    }
    case IK::Assume: {
      Val v = eval(i.src, s);
      if (v.noValue()) { s.kill(); return; }
      State t = s;
      assume(i.src, false, t);
      assume(i.src, true, s);
      if (!t.bot) s.must = false;
      return;
    }
    case IK::Point: {
      Val v = eval(i.src, s);
      if (v.noValue()) s.kill();
      return;
    }
    case IK::Call: callInstr(i, s); return;
  }
}

}  // namespace ws
