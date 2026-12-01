// Expression transfer functions and memory access checks.
#include <algorithm>
#include <cmath>
#include "analyzer.hpp"

namespace ws {

void Abs::chk(AK k, int id, Loc l, int verdict, State& s, const std::string& detail) {
  if (quiet) return;
  if (plantedBug == 7 && k == AK::OutOfBounds) verdict = 1;
  bool def = verdict == 0 && s.must;
  if (verdict != 1) s.must = false;
  if (!check) return;
  auto key = std::make_pair(id, (int)k);
  CheckRec& c = checks[key];
  c.loc = l;
  c.status |= verdict == 1 ? 1 : 2;
  if (verdict == 1) return;
  auto it = alarms.find(key);
  if (it != alarms.end()) {
    if (def && !it->second.definite) { it->second.definite = true; it->second.detail = detail; }
    return;
  }
  Alarm a;
  a.kind = k; a.loc = l; a.id = id; a.definite = def; a.detail = detail;
  a.fn = curFn; a.block = curBlock; a.cond = curCond;
  for (size_t k = 1; k < stack.size(); k++) { auto& f = stack[k]; a.path.push_back("called from " + P.locStr(f.second) + " into " + P.funcs[f.first].name); }
  // the values of the variables that the failing expression reads
  std::set<int> seen;
  std::function<void(const IExpr*)> walk = [&](const IExpr* e) {
    if (!e) return;
    if (e->k == XK::AddrVar && e->var >= 0 && P.var(e->var).ty->isScalar() && seen.insert(e->var).second && seen.size() < 7 && !P.var(e->var).temp) {
      ObjP o = s.get(e->var);
      if (o) a.facts.push_back(P.var(e->var).name + " = " + o->read(0, (int)P.var(e->var).ty->size * 8, P.var(e->var).ty, -1).str(namer()));
    }
    walk(e->a);
    walk(e->b);
  };
  walk(curCond);
  alarms[key] = a;
}

Val Abs::evalQ(const IExpr* e, const State& s) {
  quiet++;
  Val v = eval(e, const_cast<State&>(s));
  quiet--;
  return v;
}

Val Abs::eval(const IExpr* e, State& s) {
  switch (e->k) {
    case XK::Const:
      if (e->ty->isPtr()) {
        if (e->iv == 0) return Val::nullPtr();
        Val v; v.k = Val::Ptr; v.any = true; return v;
      }
      return Val::ofInt(IntVal::cst(e->iv));
    case XK::FConst: return Val::ofFlt(FloatVal::range(e->fv, e->fv));
    case XK::AddrVar: return Val::ptr(e->var, IntVal::cst(e->iv));
    case XK::FuncAddr: return Val::ptr(nv + e->fn, IntVal::cst(0));
    case XK::Load: {
      if (e->a->k == XK::AddrVar && P.isReg(e->a->var)) {
        ObjP o = s.get(e->a->var);
        Val v;
        if (!o || o->alive == 0) return v;
        v = o->read(0, (int)e->ty->size * 8, e->ty, -1);
        if (v.undef) {
          chk(AK::Uninit, e->id, e->loc, v.noValue() ? 0 : -1, s, "'" + P.var(e->a->var).name + "' may be uninitialised");
          v.undef = false;
          if (!quiet && !v.noValue()) { Obj& w = s.edit(e->a->var); if (w.cells.size() == 1) w.cells[0].v.undef = false; }
        } else if (check && !quiet && !P.var(e->a->var).temp) chk(AK::Uninit, e->id, e->loc, 1, s, "");
        return v;
      }
      return load(e->a, e->ty, e->bfOff, e->bfW, e->id, e->loc, s);
    }
    case XK::Cast: return castVal(e, eval(e->a, s), s);
    case XK::Un: {
      Val a = eval(e->a, s);
      if (a.noValue()) return a;
      if (a.k == Val::Flt) { a.f = fNeg(a.f); return a; }
      if (a.k != Val::Int) return topOf(e->ty);
      if (e->op == Op::BitNot) { a.i = iWrap(iNot(a.i), e->ty); return a; }
      IntVal r = iNeg(a.i);
      if (e->ty->sgn) {
        IntVal q = r.meet(IntVal::ofType(e->ty));
        chk(AK::Overflow, e->id, e->loc, iFits(r, e->ty) ? 1 : q.isBot() ? 0 : -1, s, "result " + r.str() + " does not fit in " + typeName(e->ty));
        a.i = q;
      } else a.i = iWrap(r, e->ty);
      return a;
    }
    case XK::PtrAdd: {
      Val a = eval(e->a, s);
      if (a.noValue()) return a;
      IntVal idx = IntVal::cst(0), d = IntVal::cst(e->iv);
      bool taint = false;
      if (e->b) {
        Val b = eval(e->b, s);
        if (b.noValue()) return Val();
        idx = b.k == Val::Int ? b.i : IntVal::ofType(e->b->ty);
        taint = b.taint;
        if (e->count >= 0) {
          i128 top = e->strict ? e->count - 1 : e->count;
          bool ok = idx.lo >= 0 && idx.hi <= top;
          IntVal q = idx.meet(IntVal::range(0, top));
          chk(AK::OutOfBounds, e->id, e->loc, ok ? 1 : q.isBot() ? 0 : -1, s, "index " + idx.str() + " into an array of " + std::to_string(e->count));
          if (!ok) {
            if (q.isBot()) return Val();
            if (!quiet) refine(e->b, Val::ofInt(q), s);
            idx = q;
          }
        }
        d = iAdd(d, iMul(idx, IntVal::cst(e->scale)));
      }
      a.taint |= taint;
      if (d.isCst() && d.lo == 0) return a;
      if (a.null) {
        bool only = a.t.empty() && !a.any;
        bool zeroOk = d.contains(0);
        if (!zeroOk || !only || !d.isCst()) {
          chk(AK::NullDeref, e->id, e->loc, only && !zeroOk ? 0 : -1, s, "arithmetic on a pointer that may be NULL");
        }
        if (!zeroOk) {
          a.null = false;
          if (only) return Val();
          if (!quiet) refine(e->a, a, s);
        }
      }
      IntVal lim = IntVal::range(-(1 << 30), 1 << 30);
      std::vector<Tgt> keep;
      bool bad = false;
      for (auto& t : a.t) {
        IntVal o = iAdd(t.off, d);
        if (!o.leq(lim)) { bad = true; o = o.meet(lim); }
        if (!o.isBot()) keep.push_back({t.base, o});
      }
      if (bad) chk(AK::OutOfBounds, e->id, e->loc, keep.empty() && !a.null && !a.any ? 0 : -1, s, "pointer arithmetic may leave every object");
      a.t = keep;
      return a;
    }
    case XK::Bin: return evalBin(e, s);
  }
  return Val();
}

Val Abs::castVal(const IExpr* e, Val a, State& s) {
  Type *from = e->a->ty, *to = e->ty;
  if (a.noValue()) { Val r; r.taint = a.taint; return r; }
  Val r;
  r.taint = a.taint;
  if (to->k == TK::Float) {
    r.k = Val::Flt;
    if (a.k == Val::Flt) {
      r.f = fRound(a.f, to->size == 4);
      if (to->size == 4 && from->size == 8) {
        bool ovf = !a.f.empty() && (std::isinf(r.f.lo) || std::isinf(r.f.hi));
        chk(AK::FloatOverflow, e->id, e->loc, ovf ? -1 : 1, s, "value " + a.f.str() + " may not fit in float");
      }
    } else r.f = fFromInt(a.i, to->size == 4);
    return r;
  }
  if (to->isPtr()) {
    if (a.k == Val::Ptr) { r = a; return r; }
    r.k = Val::Ptr;
    if (a.i.isCst() && a.i.lo == 0) r.null = true;
    else { r.any = true; r.null = a.i.contains(0); }
    return r;
  }
  r.k = Val::Int;
  if (a.k == Val::Ptr) {
    if (to->k == TK::Bool) {
      bool nn = !a.t.empty() || a.any;
      r.i = IntVal::range(a.null ? 0 : 1, nn ? 1 : 0);
    } else if (a.null && a.t.empty() && !a.any) r.i = IntVal::cst(0);
    else r.i = IntVal::ofType(to);
    return r;
  }
  if (a.k == Val::Flt) {
    if (to->k == TK::Bool) {
      int c = fCmp(Op::Ne, a.f, FloatVal::range(0, 0));
      r.i = c < 0 ? IntVal::range(0, 1) : IntVal::cst(c);
      return r;
    }
    double lo = (double)to->minVal(), hi = (double)to->maxVal();
    // truncation admits values strictly between min-1 and max+1
    double tl = std::trunc(a.f.lo), th = std::trunc(a.f.hi);
    bool hiStrict = to->size == 8;  // 2^63 and 2^64 are representable and out of range
    bool ok = !a.f.nan && !a.f.empty() && tl >= lo && (hiStrict ? th < hi : th <= hi);
    bool none = a.f.empty() || tl > hi || th < lo;
    chk(AK::FloatCast, e->id, e->loc, ok ? 1 : none ? 0 : -1, s, "value " + a.f.str() + " may not fit in " + typeName(to));
    if (none) { r.i = IntVal::bot(); return r; }
    i128 l = tl <= lo ? to->minVal() : (i128)tl, h = (hiStrict ? th >= hi : th > hi) ? to->maxVal() : (i128)th;
    r.i = IntVal::range(l, h).meet(IntVal::ofType(to));
    return r;
  }
  r.i = iWrap(a.i, to);
  return r;
}

Val Abs::evalBin(const IExpr* e, State& s) {
  Val a = eval(e->a, s);
  if (a.noValue()) return Val();
  Val b = eval(e->b, s);
  if (b.noValue()) return Val();
  Type* ty = e->a->ty;
  Val r = Val::ofInt(IntVal::range(0, 1));
  r.taint = a.taint || b.taint;
  auto bit = [&](int c) { if (c >= 0) r.i = IntVal::cst(c); return r; };
  if (ty->isPtr()) {
    bool eq = e->op == Op::Eq || e->op == Op::Ne;
    if (a.k != Val::Ptr || b.k != Val::Ptr) return e->op == Op::Sub ? topOf(e->ty) : r;
    if (eq) {
      int c = -1;
      bool an = a.null && a.t.empty() && !a.any, bn = b.null && b.t.empty() && !b.any;
      if (an && bn) c = 1;
      else if (!a.any && !b.any) {
        bool may = a.null && b.null;
        for (auto& x : a.t) for (auto& y : b.t) if (x.base == y.base && !x.off.meet(y.off).isBot()) may = true;
        // Distinct concrete objects may share a summary base, so equality is never certain there.
        if (!may) c = 0;
        else if (!a.null && !b.null && a.t.size() == 1 && b.t.size() == 1 && a.t[0].off.isCst() && b.t[0].off.isCst()) {
          ObjP o = s.get(a.t[0].base);
          if (a.t[0].base >= nv && a.t[0].base < nv + nf) c = 1;
          else if (o && !o->summary && o->alive == 1) c = 1;
        }
      } else if ((an && !b.null && b.any && b.t.empty()) || (bn && !a.null && a.any && a.t.empty())) c = 0;
      if (c >= 0 && e->op == Op::Ne) c = !c;
      return bit(c);
    }
    // ordering and subtraction need one common object
    bool common = false, other = a.any || b.any || a.null || b.null, unsure = false;
    int cmp = -2;
    IntVal diff = IntVal::bot();
    for (auto& x : a.t) for (auto& y : b.t) {
      if (x.base != y.base) { other = true; continue; }
      ObjP o = s.get(x.base);
      if (x.base >= nv + nf || (o && o->summary)) { if (!o || o->summary) unsure = true; }
      common = true;
      diff = diff.join(iSub(x.off, y.off));
      if (e->op != Op::Sub) { int c = iCmp(e->op, x.off, y.off); cmp = cmp == -2 || cmp == c ? c : -1; }
    }
    if (a.null && b.null) common = true;
    chk(AK::PtrCompare, e->id, e->loc, !other && !unsure ? 1 : !common && !a.any && !b.any ? 0 : -1, s, "the pointers may refer to different objects");
    if (!common && !a.any && !b.any) return Val();
    if (e->op == Op::Sub) {
      r.i = a.any || b.any || (a.null && b.null) ? IntVal::ofType(e->ty) : iDiv(diff, IntVal::cst(e->scale));
      return r;
    }
    if (a.any || b.any || (a.null && b.null)) return r;
    return bit(cmp);
  }
  if (ty->k == TK::Float) {
    if (e->ty->k == TK::Float) {
      bool ov, nn, dz;
      FloatVal q = fArith(e->op, a.f, b.f, ty->size == 4, ov, nn, dz);
      if (e->op == Op::Div) chk(AK::DivZero, e->id, e->loc, dz ? (b.f.lo == 0 && b.f.hi == 0 && !b.f.nan && !a.f.nan && !(a.f.lo <= 0 && a.f.hi >= 0) && !std::isinf(a.f.lo) && !std::isinf(a.f.hi) ? 0 : -1) : 1, s, "divisor " + b.f.str() + " may be zero");
      chk(AK::FloatOverflow, e->id, e->loc, ov ? -1 : 1, s, "result " + q.str() + " may be infinite");
      chk(AK::FloatNan, e->id, e->loc, nn ? -1 : 1, s, "operands " + a.f.str() + " and " + b.f.str());
      r.k = Val::Flt;
      r.f = q;
      return r;
    }
    return bit(fCmp(e->op, a.f, b.f));
  }
  if (a.k != Val::Int || b.k != Val::Int) return topOf(e->ty);
  IntVal q;
  switch (e->op) {
    case Op::Add: q = iAdd(a.i, b.i); break;
    case Op::Sub: q = iSub(a.i, b.i); break;
    case Op::Mul: q = iMul(a.i, b.i); break;
    case Op::Div: case Op::Mod: {
      bool z = b.i.contains(0), only = b.i.isCst() && b.i.lo == 0;
      chk(AK::DivZero, e->id, e->loc, !z ? 1 : only ? 0 : -1, s, "divisor is " + b.i.str());
      if (only) return Val();
      IntVal nz = b.i, zero = IntVal::cst(0);
      iAssume(Op::Ne, nz, zero);
      if (z && !quiet) refine(e->b, Val::ofInt(nz), s);
      if (nz.isBot()) nz = b.i;
      if (ty->sgn) {
        bool mayOv = a.i.contains(ty->minVal()) && nz.contains(-1);
        bool mustOv = mayOv && a.i.isCst() && nz.isCst();
        chk(AK::Overflow, e->id, e->loc, !mayOv ? 1 : mustOv ? 0 : -1, s, "minimum value divided by -1");
        if (mustOv) return Val();
      }
      q = e->op == Op::Div ? iDiv(a.i, nz) : iMod(a.i, nz);
      r.i = q.meet(IntVal::ofType(e->ty));
      return r;
    }
    case Op::Shl: case Op::Shr: {
      int w = (int)e->ty->size * 8;
      bool ok = b.i.lo >= 0 && b.i.hi < w;
      IntVal sh = b.i.meet(IntVal::range(0, w - 1));
      if (e->op == Op::Shr) {
        chk(AK::Shift, e->id, e->loc, ok ? 1 : sh.isBot() ? 0 : -1, s, "shift count " + b.i.str() + " for " + std::to_string(w) + " bits");
        if (!ok && !sh.isBot() && !quiet) refine(e->b, Val::ofInt(sh), s);
        r.i = iShr(a.i, sh);
        return r;
      }
      if (!e->ty->sgn) {
        chk(AK::Shift, e->id, e->loc, ok ? 1 : sh.isBot() ? 0 : -1, s, "shift count " + b.i.str() + " for " + std::to_string(w) + " bits");
        r.i = iWrap(iShl(a.i, sh), e->ty);
        return r;
      }
      IntVal na = a.i.meet(IntVal::range(0, e->ty->maxVal()));
      IntVal x = iShl(na, sh), y = x.meet(IntVal::ofType(e->ty));
      bool safe = ok && a.i.lo >= 0 && iFits(x, e->ty);
      chk(AK::Shift, e->id, e->loc, safe ? 1 : y.isBot() ? 0 : -1, s, a.i.str() + " << " + b.i.str() + " in " + typeName(e->ty));
      r.i = y;
      return r;
    }
    case Op::And: r.i = iWrap(iAnd(a.i, b.i), e->ty); return r;
    case Op::Or: r.i = iWrap(iOr(a.i, b.i), e->ty); return r;
    case Op::Xor: r.i = iWrap(iXor(a.i, b.i), e->ty); return r;
    default: {
      int c = iCmp(e->op, a.i, b.i);
      if (c < 0 && (s.oct || s.poly)) {
        // the relational domains may decide the comparison
        Lin x = lin(e->a, s), y = lin(e->b, s);
        Lin d = linSub(x, y);
        i128 lo, hi;
        linRange(d, s, lo, hi);
        if (lo <= hi) { IntVal dv; dv.lo = lo; dv.hi = hi; c = iCmp(e->op, dv, IntVal::cst(0)); }
      }
      return bit(c);
    }
  }
  if (e->op == Op::Sub && !inLin && !q.isCst() && (e->ty->sgn || iFits(q, e->ty))) {
    // Differences are where relations between variables pay off.
    inLin = true;
    Lin d = linSub(lin(e->a, s), lin(e->b, s));
    inLin = false;
    i128 lo, hi;
    linRange(d, s, lo, hi);
    IntVal n = q.meet(IntVal::range(std::max(lo, q.lo), std::min(hi, q.hi)));
    if (!n.isBot()) q = n;
  }
  if (e->ty->sgn) {
    IntVal t = IntVal::ofType(e->ty), m = q.meet(t);
    bool ok = iFits(q, e->ty);
    chk(AK::Overflow, e->id, e->loc, ok ? 1 : m.isBot() ? 0 : -1, s, a.i.str() + " " + opText(e->op) + " " + b.i.str() + " = " + q.str() + " does not fit in " + typeName(e->ty));
    r.i = m;
  } else r.i = iWrap(q, e->ty);
  return r;
}

// --- memory -------------------------------------------------------------------

Abs::Acc Abs::access(const IExpr* addr, const Val& a, i64 size, int align, bool write, int id, Loc l, State& s) {
  Acc r;
  if (a.k != Val::Ptr) { r.any = !a.noValue(); if (r.any) chk(AK::InvalidPtr, id, l, -1, s, "not a pointer"); return r; }
  struct Fail { bool f = false; std::string d; };
  std::map<AK, Fail> fails;
  auto fail = [&](AK k, const std::string& d) { if (!fails[k].f) { fails[k].f = true; fails[k].d = d; } };
  if (a.null) fail(AK::NullDeref, "the pointer may be NULL");
  if (a.any) { fail(AK::InvalidPtr, "the pointer is unknown"); r.any = true; }
  for (auto& t : a.t) {
    if (t.base >= nv && t.base < nv + nf) { fail(AK::InvalidPtr, "data access through a function pointer"); continue; }
    ObjP o = s.get(t.base);
    if (!o || o->alive == 0) { fail(AK::Dangling, "'" + baseName(t.base) + "' no longer exists"); continue; }
    if (o->alive == 2) fail(AK::Dangling, "'" + baseName(t.base) + "' may no longer exist");
    IntVal off = t.off;
    bool ok = off.lo >= 0 && off.hi + size <= o->size.lo;
    if (!ok && off.lo >= 0 && addr && s.oct && t.off.lo >= 0) {
      auto& inf = info[(size_t)curFn];
      auto it = inf.sizeOf.find(t.base);
      Lin L;
      if (it != inf.sizeOf.end() && a.t.size() == 1 && size == inf.pack[(size_t)it->second].unit && ghostIndex(addr, t.base, size, s, L)) ok = proveLess(L, it->second, 1, s);
    }
    if (!ok) {
      IntVal q = off.meet(IntVal::range(0, std::max<i128>(o->size.hi - size, -1)));
      fail(AK::OutOfBounds, "offset " + off.str() + " with " + std::to_string(size) + " bytes in '" + baseName(t.base) + "' of " + o->size.str() + " bytes");
      if (q.isBot()) continue;
      off = q;
    }
    if (align > 1) {
      IntVal al;
      al.lo = -((i128)1 << 40); al.hi = (i128)1 << 40; al.m = align; al.r = 0;
      bool aligned = off.isCst() ? off.lo % align == 0 : off.m % align == 0 && off.r % align == 0;
      if (!aligned) {
        fail(AK::Misaligned, "offset " + off.str() + " is not a multiple of " + std::to_string(align));
        off = off.meet(al);
        if (off.isBot()) continue;
      }
    }
    if (write && curFn != P.initFn && t.base < nv && P.var(t.base).readOnly) { fail(AK::ReadOnlyWrite, "string literal"); continue; }
    r.t.push_back({t.base, off});
  }
  static const AK kinds[] = {AK::NullDeref, AK::InvalidPtr, AK::Dangling, AK::OutOfBounds, AK::Misaligned, AK::ReadOnlyWrite};
  bool none = r.t.empty() && !r.any;
  for (AK k : kinds) {
    auto it = fails.find(k);
    bool isReg = addr && addr->k == XK::AddrVar && addr->iv == 0;
    if (it == fails.end()) { if (!isReg && (k != AK::Misaligned || align > 1) && (k != AK::ReadOnlyWrite || write) && k != AK::InvalidPtr) chk(k, id, l, 1, s, ""); }
    else chk(k, id, l, none && fails.size() == 1 ? 0 : -1, s, it->second.d);
  }
  if (!quiet && addr && !fails.empty() && !none) {
    Val n = a;
    n.null = false;
    n.t = r.t;
    refine(addr, n, s);
  }
  return r;
}

// Concrete byte offsets an access may hit; false when there are too many.
bool Abs::offsetsOf(const Obj& o, const IntVal& off, i64 size, std::vector<i64>& out, bool& strong) const {
  strong = false;
  if (o.stride > 0) {
    i128 g = off.m == 0 ? 0 : off.m;
    i64 st = o.stride;
    i128 x = g, y = st;
    if (g == 0) { out.push_back((i64)(((off.r % st) + st) % st)); return true; }
    while (y) { i128 t = x % y; x = y; y = t; }
    i64 step = (i64)x;
    if (st / step > 64) return false;
    for (i64 k = (i64)(((off.r % step) + step) % step); k < st; k += step) out.push_back(k);
    (void)size;
    return true;
  }
  i128 step = off.isCst() ? 1 : std::max<i128>(off.m, 1);
  if ((off.hi - off.lo) / step > 64) return false;
  for (i128 k = off.lo; k <= off.hi; k += step) if (off.contains(k)) out.push_back((i64)k);
  strong = out.size() == 1 && !o.summary;
  return true;
}

Val Abs::loadFrom(const Acc& a, const IExpr* addr, Type* ty, int bfOff, int bfW, const State& s) {
  Val r;
  bool first = true;
  auto add = [&](const Val& v) { if (first) r = v; else r = r.join(v); first = false; };
  if (a.any) { add(topOf(ty, bfW)); r.undef = false; }
  for (auto& t : a.t) {
    ObjP o = s.get(t.base);
    std::vector<i64> offs;
    bool strong;
    i64 sub = bfOff >= 0 ? bfOff : 0;
    int w = bfOff >= 0 ? bfW : (int)ty->size * 8;
    Val v;
    bool f2 = true;
    if (offsetsOf(*o, t.off, ty->size, offs, strong)) {
      for (i64 x : offs) { Val q = o->read(x * 8 + sub, w, ty, bfW); v = f2 ? q : v.join(q); f2 = false; }
    } else {
      // Every cell of this shape may be read.
      bool same = bfOff < 0;
      for (auto& c : o->cells) if (c.w != w || (c.ty->k != ty->k && c.v.k != Val::None)) same = false;
      if (o->cells.empty() || !same) {
        bool und = o->dflt & 1, tn = false;
        for (auto& c : o->cells) { und |= c.v.undef; tn |= c.v.taint; }
        if (o->cells.empty() && !(o->dflt & 4)) {
          if (o->dflt & 2) v = zeroOf(ty);
        } else v = topOf(ty, bfW);
        v.undef = und;
        v.taint = tn;
      } else {
        if (o->dflt & 4) v = topOf(ty, bfW); else if (o->dflt & 2) v = zeroOf(ty);
        v.undef = o->dflt & 1;
        for (auto& c : o->cells) v = v.join(o->read(c.off, c.w, ty, bfW));
        if (t.off.m != 0 && !((t.off.m * 8) % w == 0 && (t.off.r * 8) % w == 0)) { bool u = v.undef; v = topOf(ty, bfW); v.undef = u; }
      }
    }
    if (v.undef) {
      bool init = t.off.hi + ty->size <= o->prefix;
      if (!init && s.oct && a.t.size() == 1 && addr) {
        auto& inf = info[(size_t)curFn];
        auto it = inf.prefOf.find(t.base);
        Lin L;
        if (it != inf.prefOf.end() && inf.pack[(size_t)it->second].unit == ty->size && ghostIndex(addr, t.base, ty->size, s, L)) init = proveLess(L, it->second, 1, s);
      }
      if (init) v.undef = false;
    }
    add(v);
  }
  return r;
}

Val Abs::load(const IExpr* addr, Type* ty, int bfOff, int bfW, int id, Loc l, State& s) {
  Val a = eval(addr, s);
  if (a.noValue()) return Val();
  Acc acc = access(addr, a, ty->size, ty->align, false, id, l, s);
  if (acc.t.empty() && !acc.any) return Val();
  Val v = loadFrom(acc, addr, ty, bfOff, bfW, s);
  chk(AK::Uninit, id, l, !v.undef ? 1 : v.noValue() ? 0 : -1, s, "the memory may be uninitialised");
  v.undef = false;
  return v;
}

void Abs::storeTo(const Acc& a, const IExpr* addr, Type* ty, int bfOff, int bfW, const Val& v0, State& s) {
  Val v = v0;
  if (bfOff >= 0 && v.k == Val::Int) {
    IntVal rg = ty->k == TK::Bool ? IntVal::range(0, 1) : ty->sgn ? IntVal::range(-pow2(bfW - 1), pow2(bfW - 1) - 1) : IntVal::range(0, pow2(bfW) - 1);
    if (!v.i.leq(rg)) v.i = bfW < 64 ? [&] {  // wrap into the field
      if (v.i.isCst()) { i128 m = pow2(bfW), x = ((v.i.lo % m) + m) % m; if (ty->sgn && x > rg.hi) x -= m; return IntVal::cst(x); }
      return rg; }() : rg;
  }
  if (a.any) { havocAll(s); }
  int w = bfOff >= 0 ? bfW : (int)ty->size * 8;
  i64 sub = bfOff >= 0 ? bfOff : 0;
  for (auto& t : a.t) {
    ObjP old = s.get(t.base);
    if (!old) continue;
    std::vector<i64> offs;
    bool strong;
    bool known = offsetsOf(*old, t.off, ty->size, offs, strong);
    strong = strong && a.t.size() == 1 && !a.any;
    Obj& o = s.edit(t.base);
    bool nonZero = v.undef || !(v.k == Val::Int && v.i.isCst() && v.i.lo == 0);
    if (o.nulMax >= 0 && t.off.lo <= o.nulMax && nonZero) o.nulMax = -1;
    if (known) {
      for (i64 x : offs) {
        if (strong) o.write(x * 8 + sub, w, ty, v);
        else o.weak(x * 8 + sub, w, ty, bfW, v);
      }
    } else {
      bool same = bfOff < 0;
      for (auto& c : o.cells) if (c.w != w || (c.v.k != v.k && c.v.k != Val::None)) same = false;
      if (t.off.m != 0 && !((t.off.m * 8) % w == 0 && (t.off.r * 8) % w == 0)) same = false;
      for (auto& c : o.cells) {
        bool und = c.v.undef || v.undef, tn = c.v.taint || v.taint;
        c.v = same ? c.v.join(v) : c.v.k == Val::None ? topOf(c.ty) : topOf(c.ty, c.w == c.ty->size * 8 ? -1 : c.w);
        c.v.undef = und;
        c.v.taint = tn;
      }
      o.dflt |= 4;
      if (v.undef) o.dflt |= 1;
    }
    // Growing the initialised prefix.
    if (v.undef) continue;
    if (bfOff < 0 && a.t.size() == 1 && !a.any && !old->summary) {
      if (t.off.hi <= o.prefix) o.prefix = std::max(o.prefix, (i64)t.off.lo + ty->size);
      if (!nonZero && ty->size == 1 && t.off.isCst() && t.off.lo <= o.prefix && (o.nulMax < 0 || t.off.lo < o.nulMax)) o.nulMax = (i64)t.off.lo;
      auto& inf = info[(size_t)curFn];
      auto it = inf.prefOf.find(t.base);
      if (it != inf.prefOf.end() && s.oct && addr && inf.pack[(size_t)it->second].unit == ty->size) {
        Lin L;
        int g = it->second;
        if (ghostIndex(addr, t.base, ty->size, s, L) && proveLess(L, g, 0, s)) {
          // index <= prefix, so the prefix becomes at least index + 1
          auto oc = std::make_shared<Octagon>(*s.oct);
          if (L.t.size() == 1 && L.t[0].second == 1 && L.exact()) {
            int x = inf.octOf.count(L.t[0].first) ? inf.octOf.at(L.t[0].first) : -1;
            if (x >= 0) {
              // max(g, x + c + 1): exact when the old prefix is known to be <= index + 1
              Octagon n = *oc;
              i64 le = oc->bound(g, 1, x, -1);
              n.assignVar(g, 1, x, (i64)L.lo + 1);
              if (le != Octagon::INF && le <= L.lo + 1) *oc = n;
              else *oc = oc->join(n);  // the prefix is one of the two; both bounds are valid facts about it
            }
          } else if (L.t.empty() && L.exact()) {
            i64 c = (i64)L.lo + 1;
            if (oc->upper(g) <= c) { oc->forget(g); oc->setRange(g, c, c); }
          }
          s.oct = oc;
        }
      }
    }
  }
}

void Abs::havocObj(int base, State& s, bool undef) {
  ObjP p = s.get(base);
  if (!p) return;
  Obj& o = s.edit(base);
  for (auto& c : o.cells) {
    bool u = c.v.undef || undef;
    c.v = topOf(c.ty, c.w == c.ty->size * 8 ? -1 : c.w);
    c.v.undef = u;
  }
  o.dflt |= undef ? 5 : 4;
  o.nulMax = -1;
}

// A write through a pointer about which nothing is known.
void Abs::havocAll(State& s) {
  for (size_t c = 0; c < s.mem.size(); c++) {
    if (!s.mem[c]) continue;
    for (int k = 0; k < CHUNK; k++) {
      int b = (int)c * CHUNK + k;
      ObjP o = s.get(b);
      if (!o || o->alive == 0 || (b >= nv && b < nv + nf)) continue;
      if (b < nv && P.isReg(b)) continue;
      havocObj(b, s, false);
    }
  }
}

void Abs::weakRegion(int base, i64 lo, i64 hi, State& s) {
  Obj& o = s.edit(base);
  for (auto& c : o.cells) {
    if (o.stride == 0 && (c.off >= hi * 8 || c.off + c.w <= lo * 8)) continue;
    bool u = c.v.undef;
    c.v = topOf(c.ty, c.w == c.ty->size * 8 ? -1 : c.w);
    c.v.undef = u;
  }
  o.dflt |= 4;
  o.nulMax = -1;
}

}  // namespace ws
