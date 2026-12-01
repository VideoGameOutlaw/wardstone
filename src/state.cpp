#include "state.hpp"

#include <algorithm>
#include <cmath>

namespace ws {

static Val combine(const Val& a, const Val& b, const std::vector<i128>* thr) {
  if (a.k == Val::None || b.k == Val::None || a.noValue() || b.noValue()) {
    Val r = (a.k == Val::None || a.noValue()) ? b : a;
    r.undef = a.undef || b.undef;
    r.taint = a.taint || b.taint;
    return r;
  }
  Val r = a;
  r.undef |= b.undef;
  r.taint |= b.taint;
  switch (a.k) {
    case Val::Int: r.i = thr ? a.i.widen(b.i, *thr) : a.i.join(b.i); break;
    case Val::Flt: r.f = thr ? a.f.widen(b.f) : a.f.join(b.f); break;
    case Val::Ptr: {
      r.null |= b.null;
      r.any |= b.any;
      r.t.clear();
      size_t x = 0, y = 0;
      while (x < a.t.size() || y < b.t.size()) {
        if (y >= b.t.size() || (x < a.t.size() && a.t[x].base < b.t[y].base)) r.t.push_back(a.t[x++]);
        else if (x >= a.t.size() || b.t[y].base < a.t[x].base) r.t.push_back(b.t[y++]);
        else { r.t.push_back({a.t[x].base, thr ? a.t[x].off.widen(b.t[y].off, *thr) : a.t[x].off.join(b.t[y].off)}); x++; y++; }
      }
      break;
    }
    default: break;
  }
  return r;
}
Val Val::join(const Val& b) const { return combine(*this, b, nullptr); }
Val Val::widen(const Val& b, const std::vector<i128>& thr) const { return combine(*this, b, &thr); }

bool Val::leq(const Val& b) const {
  if ((undef && !b.undef) || (taint && !b.taint)) return false;
  if (noValue()) return true;
  if (k != b.k) return false;
  switch (k) {
    case Int: return i.leq(b.i);
    case Flt: return f.leq(b.f);
    case Ptr: {
      if ((null && !b.null) || (any && !b.any)) return false;
      size_t y = 0;
      for (auto& x : t) {
        while (y < b.t.size() && b.t[y].base < x.base) y++;
        if (y >= b.t.size() || b.t[y].base != x.base || !x.off.leq(b.t[y].off)) return false;
      }
      return true;
    }
    default: return true;
  }
}

Val Val::meet(const Val& b) const {
  Val r = *this;
  if (k != b.k) return r;
  if (k == Int) r.i = i.meet(b.i);
  else if (k == Flt) r.f = f.meet(b.f);
  else if (k == Ptr && !any && !b.any) {
    r.null = null && b.null;
    r.t.clear();
    for (auto& x : t) for (auto& y : b.t) if (x.base == y.base) {
      IntVal o = x.off.meet(y.off);
      if (!o.isBot()) r.t.push_back({x.base, o});
    }
  }
  r.undef = undef && b.undef;
  return r;
}

std::string Val::str(const std::function<std::string(int)>& nm) const {
  std::string s;
  if (!noValue()) {
    if (k == Int) s = i.str();
    else if (k == Flt) s = f.str();
    else {
      for (auto& x : t) s += (s.empty() ? "" : ", ") + ("&" + nm(x.base)) + (x.off.isCst() && x.off.lo == 0 ? "" : "+" + x.off.str());
      if (null) s += std::string(s.empty() ? "" : ", ") + "NULL";
      if (any) s += std::string(s.empty() ? "" : ", ") + "unknown";
      s = "{" + s + "}";
    }
  }
  if (undef) s += s.empty() ? "uninitialised" : " or uninitialised";
  return s.empty() ? "empty" : s;
}

static IntVal bfRange(const Type* ty, int w) {
  if (ty->k == TK::Bool) return IntVal::range(0, 1);
  if (ty->sgn) return IntVal::range(-pow2(w - 1), pow2(w - 1) - 1);
  return IntVal::range(0, pow2(w) - 1);
}

Val topOf(const Type* ty, int bfW) {
  if (ty->k == TK::Float) return Val::ofFlt(FloatVal::top());
  if (ty->isPtr()) { Val v; v.k = Val::Ptr; v.null = v.any = true; return v; }
  return Val::ofInt(bfW > 0 ? bfRange(ty, bfW) : IntVal::ofType(ty));
}
Val zeroOf(const Type* ty) {
  if (ty->k == TK::Float) return Val::ofFlt(FloatVal::range(0, 0));
  if (ty->isPtr()) return Val::nullPtr();
  return Val::ofInt(IntVal::cst(0));
}

static Val::K kindOf(const Type* ty) { return ty->k == TK::Float ? Val::Flt : ty->isPtr() ? Val::Ptr : Val::Int; }

Val Obj::read(i64 off, int w, Type* ty, int bfW) const {
  auto it = std::lower_bound(cells.begin(), cells.end(), off, [](const Cell& c, i64 o) { return c.off < o; });
  if (it != cells.end() && it->off == off && it->w == w) {
    if (it->v.k == Val::None) {  // only uninitialised so far
      Val r;
      r.undef = it->v.undef;
      r.taint = it->v.taint;
      return r;
    }
    if (it->v.k == kindOf(ty)) {
      if (ty->isPtr() || ty->k == TK::Float) return it->v;
      Val r = it->v;
      r.i = bfW > 0 ? (r.i.leq(bfRange(ty, bfW)) ? r.i : bfRange(ty, bfW)) : iWrap(r.i, ty);
      return r;
    }
    Val r = topOf(ty, bfW);
    r.undef = it->v.undef;
    r.taint = it->v.taint;
    return r;
  }
  if (it != cells.begin()) --it;
  i64 covered = 0;
  bool any = false, undef = false, taint = false;
  for (; it != cells.end() && it->off < off + w; ++it) {
    if (it->off + it->w <= off) continue;
    any = true;
    undef |= it->v.undef;
    taint |= it->v.taint;
    covered += std::min(off + w, it->off + it->w) - std::max(off, it->off);
  }
  if (!any) {
    Val r;
    if (dflt & 4) r = topOf(ty, bfW);
    else if (dflt & 2) r = zeroOf(ty);
    r.undef = dflt & 1;
    return r;
  }
  Val r = topOf(ty, bfW);
  r.undef = undef || (covered < w && (dflt & 1));
  r.taint = taint;
  return r;
}

static Type* byteType() {
  static Type t = [] { Type x; x.k = TK::Int; x.size = 1; x.align = 1; x.sgn = false; return x; }();
  return &t;
}

void Obj::write(i64 off, int w, Type* ty, const Val& v) {
  std::vector<Cell> add;
  size_t i = 0;
  while (i < cells.size() && cells[i].off + cells[i].w <= off) i++;
  size_t b = i;
  while (i < cells.size() && cells[i].off < off + w) {
    const Cell& c = cells[i];
    if (c.off < off || c.off + c.w > off + w) {
      // Keep the uncovered pieces as opaque bytes (or one opaque run of bits).
      auto piece = [&](i64 x, i64 y) {
        while (x < y) {
          i64 n = std::min<i64>(8 - x % 8, y - x);
          Val t = Val::ofInt(IntVal::range(0, pow2((int)n) - 1));
          t.undef = c.v.undef;
          t.taint = c.v.taint;
          add.push_back({x, (int)n, byteType(), t});
          x += n;
        }
      };
      if (c.off < off) piece(c.off, off);
      if (c.off + c.w > off + w) piece(off + w, c.off + c.w);
    }
    i++;
  }
  Cell n{off, w, ty, v};
  add.push_back(n);
  std::sort(add.begin(), add.end(), [](const Cell& x, const Cell& y) { return x.off < y.off; });
  if (add.size() == 1 && i == b + 1) { cells[b] = add[0]; return; }
  cells.erase(cells.begin() + (long)b, cells.begin() + (long)i);
  cells.insert(cells.begin() + (long)b, add.begin(), add.end());
}

void Obj::weak(i64 off, int w, Type* ty, int bfW, const Val& v) {
  // Overlapping cells of another shape cannot be joined with v, so make them opaque first.
  bool exact = false, over = false;
  for (auto& c : cells) if (c.off < off + w && c.off + c.w > off) { if (c.off == off && c.w == w && (c.v.k == v.k || c.v.k == Val::None || v.k == Val::None)) exact = true; else over = true; }
  if (over && !exact) {
    i64 a = off / 8 * 8, e = (off + w + 7) / 8 * 8;
    for (auto& c : cells) if (c.off < off + w && c.off + c.w > off) { a = std::min(a, c.off / 8 * 8); e = std::max(e, (c.off + c.w + 7) / 8 * 8); }
    explode(a, e - a);
    if (v.undef || v.taint) for (auto& c : cells) if (c.off < off + w && c.off + c.w > off) { c.v.undef |= v.undef; c.v.taint |= v.taint; }
    return;
  }
  Val old = read(off, w, ty, bfW);
  write(off, w, ty, old.join(v));
}

void Obj::explode(i64 off, i64 w) {
  std::vector<Cell> out;
  i64 a = off, e = off + w;
  for (bool ch = true; ch;) {
    ch = false;
    for (auto& c : cells) if (c.off < e && c.off + c.w > a) {
      i64 x = c.off / 8 * 8, y = (c.off + c.w + 7) / 8 * 8;
      if (x < a) { a = x; ch = true; }
      if (y > e) { e = y; ch = true; }
    }
  }
  for (i64 x = a; x < e; x += 8) {
    Val t = read(x, 8, byteType(), -1);
    Val r = topOf(byteType());
    r.undef = t.undef;
    r.taint = t.taint;
    out.push_back({x, 8, byteType(), r});
  }
  for (auto& c : cells) if (c.off + c.w <= a || c.off >= e) out.push_back(c);
  std::sort(out.begin(), out.end(), [](const Cell& x, const Cell& y) { return x.off < y.off; });
  cells = out;
}

static bool leqAlive(uint8_t a, uint8_t b) { return a == b || b == 2; }

bool Obj::leq(const Obj& b) const {
  if (!leqAlive(alive, b.alive) || (summary && !b.summary) || !size.leq(b.size) || prefix < b.prefix || (lowered && !b.lowered) || stride != b.stride) return false;
  if (b.nulMax >= 0 && (nulMax < 0 || nulMax > b.nulMax)) return false;
  if (dflt & ~b.dflt) {
    if (!((b.dflt & 4) && (dflt & ~b.dflt) == 2)) return false;
  }
  for (auto& c : b.cells) if (!read(c.off, c.w, c.ty, -1).leq(c.v)) return false;
  for (auto& c : cells) {
    Val q = b.read(c.off, c.w, c.ty, -1);
    if (!c.v.leq(q)) return false;
  }
  return true;
}

ObjP joinObj(const ObjP& a, const ObjP& b, const std::vector<i128>* thr) {
  if (a == b) return a;
  if (!a || !b) {
    const ObjP& q = a ? a : b;
    if (q->alive == 0) return q;
    auto r = std::make_shared<Obj>(*q);
    r->alive = 2;
    return r;
  }
  // A dead object has no contents worth keeping.
  if (a->alive == 0 && b->alive == 0) {
    auto r = std::make_shared<Obj>(*a);
    r->size = a->size.join(b->size);
    r->summary = a->summary || b->summary;
    r->cells.clear();
    return r;
  }
  if (a->alive == 0 || b->alive == 0) {
    auto r = std::make_shared<Obj>(a->alive ? *a : *b);
    r->alive = 2;
    r->size = a->size.join(b->size);
    r->summary = a->summary || b->summary;
    return r;
  }
  Obj x = *a, y = *b;
  if (x.stride != y.stride) {  // only possible for heap objects allocated with different shapes
    x.cells.clear(); y.cells.clear();
    x.stride = y.stride = 0;
    x.dflt = y.dflt = 7;
    x.prefix = y.prefix = 0;
    x.nulMax = y.nulMax = -1;
  }
  for (bool ch = true; ch;) {
    ch = false;
    size_t i = 0, j = 0;
    while (i < x.cells.size() && j < y.cells.size()) {
      const Cell &c = x.cells[i], &d = y.cells[j];
      if (c.off + c.w <= d.off) { i++; continue; }
      if (d.off + d.w <= c.off) { j++; continue; }
      bool same = c.off == d.off && c.w == d.w && (c.v.k == d.v.k || c.v.k == Val::None || d.v.k == Val::None);
      if (same) { i++; j++; continue; }
      bool bytes = c.w == 8 && d.w == 8 && c.off == d.off;
      if (bytes) { i++; j++; continue; }
      i64 lo = std::min(c.off, d.off) / 8 * 8, hi = (std::max(c.off + c.w, d.off + d.w) + 7) / 8 * 8;
      x.explode(lo, hi - lo);
      y.explode(lo, hi - lo);
      ch = true;
      break;
    }
  }
  auto r = std::make_shared<Obj>(x);
  r->alive = x.alive == y.alive ? x.alive : 2;
  r->summary = x.summary || y.summary;
  r->size = thr ? x.size.widen(y.size, *thr) : x.size.join(y.size);
  r->prefix = std::min(x.prefix, y.prefix);
  r->lowered = x.lowered || y.lowered;
  r->dflt = x.dflt | y.dflt;
  r->nulMax = x.nulMax < 0 || y.nulMax < 0 ? -1 : std::max(x.nulMax, y.nulMax);
  if (thr && r->nulMax > x.nulMax) r->nulMax = -1;
  r->cells.clear();
  size_t i = 0, j = 0;
  auto put = [&](const Cell& k, const Val& u, const Val& v) {
    Val q = u.k != Val::None && v.k != Val::None && u.k != v.k ? topOf(k.ty) : thr ? u.widen(v, *thr) : u.join(v);
    if (thr && q.k == Val::Int && !k.ty->isPtr() && k.ty->k != TK::Float) {  // extrapolation stays inside the type
      IntVal ty = k.w == k.ty->size * 8 ? IntVal::ofType(k.ty) : bfRange(k.ty, k.w);
      if ((u.k != Val::Int || u.i.leq(ty)) && (v.k != Val::Int || v.i.leq(ty))) q.i = q.i.meet(ty);
    }
    q.undef = u.undef || v.undef;
    q.taint = u.taint || v.taint;
    r->cells.push_back({k.off, k.w, k.ty, q});
  };
  while (i < x.cells.size() || j < y.cells.size()) {
    if (j >= y.cells.size() || (i < x.cells.size() && x.cells[i].off < y.cells[j].off)) { const Cell& c = x.cells[i++]; put(c, c.v, y.read(c.off, c.w, c.ty, -1)); }
    else if (i >= x.cells.size() || y.cells[j].off < x.cells[i].off) { const Cell& c = y.cells[j++]; put(c, x.read(c.off, c.w, c.ty, -1), c.v); }
    else { put(x.cells[i].v.k == Val::None ? y.cells[j] : x.cells[i], x.cells[i].v, y.cells[j].v); i++; j++; }
  }
  return r;
}

void State::set(int base, ObjP o) {
  size_t c = (size_t)base / CHUNK;
  if (c >= mem.size()) mem.resize(c + 1);
  auto n = mem[c] ? std::make_shared<Chunk>(*mem[c]) : std::make_shared<Chunk>();
  (*n)[(size_t)base % CHUNK] = std::move(o);
  mem[c] = n;
}

Obj& State::edit(int base) {
  ObjP o = get(base);
  auto n = std::make_shared<Obj>(o ? *o : Obj{});
  Obj& r = *n;
  set(base, n);
  return r;
}

bool State::leq(const State& b) const {
  if (bot) return true;
  if (b.bot) return false;
  size_t n = std::max(mem.size(), b.mem.size());
  for (size_t c = 0; c < n; c++) {
    if (c < mem.size() && c < b.mem.size() && mem[c] == b.mem[c]) continue;
    for (int k = 0; k < CHUNK; k++) {
      ObjP p = get((int)c * CHUNK + k), q = b.get((int)c * CHUNK + k);
      if (p == q) continue;
      if (!q) { if (p->alive != 0) return false; continue; }
      if (!p) { if (q->alive == 1) return false; continue; }
      if (p->alive == 0) { if (q->alive == 1) return false; continue; }
      if (!p->leq(*q)) return false;
    }
  }
  if (b.oct && !(oct && (oct == b.oct || oct->leq(*b.oct)))) return false;
  try {
    if (b.poly && !(poly && (poly == b.poly || poly->leq(*b.poly)))) return false;
  } catch (PolyOverflow&) { return false; }
  for (auto& g : b.guards) if (std::find(guards.begin(), guards.end(), g) == guards.end()) return false;
  for (auto& s : b.sym) {
    bool in = false;
    for (auto& q : sym) in |= q.var == s.var && q.e == s.e;
    if (!in) return false;
  }
  return true;
}

static State merge(const State& a, const State& b, const std::vector<i128>* thr, bool dropRel) {
  if (a.bot) return b;
  if (b.bot) { return a; }
  State r;
  r.bot = false;
  r.must = a.must || b.must;
  size_t n = std::max(a.mem.size(), b.mem.size());
  r.mem.resize(n);
  for (size_t c = 0; c < n; c++) {
    if (c < a.mem.size() && c < b.mem.size() && a.mem[c] == b.mem[c]) { r.mem[c] = a.mem[c]; continue; }
    auto ch = std::make_shared<Chunk>();
    for (int k = 0; k < CHUNK; k++) (*ch)[(size_t)k] = joinObj(a.get((int)c * CHUNK + k), b.get((int)c * CHUNK + k), thr);
    r.mem[c] = ch;
  }
  if (a.oct && b.oct && !dropRel) {
    if (a.oct == b.oct) r.oct = a.oct;
    else r.oct = std::make_shared<Octagon>(thr ? a.oct->widen(*b.oct) : a.oct->join(*b.oct));
  }
  if (a.poly && b.poly && !dropRel) {
    if (a.poly == b.poly) r.poly = a.poly;
    else try { r.poly = std::make_shared<Poly>(thr ? a.poly->widen(*b.poly) : a.poly->join(*b.poly)); } catch (PolyOverflow&) {}
  }
  for (auto& g : a.guards) if (std::find(b.guards.begin(), b.guards.end(), g) != b.guards.end()) r.guards.push_back(g);
  for (auto& s : a.sym) for (auto& q : b.sym) if (q.var == s.var && q.e == s.e) r.sym.push_back(s);
  return r;
}
State State::join(const State& b) const { return merge(*this, b, nullptr, false); }
State State::widen(const State& b, const std::vector<i128>& thr, bool dropRel) const { return merge(*this, b, &thr, dropRel); }

void State::dropSym(int var, const std::function<bool(const IExpr*, int)>& uses) {
  sym.erase(std::remove_if(sym.begin(), sym.end(), [&](const Sym& s) { return s.var == var || uses(s.e, var); }), sym.end());
}

}  // namespace ws
