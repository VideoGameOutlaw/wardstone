// Abstract models of the supported library functions.
#include <algorithm>
#include <cmath>
#include "analyzer.hpp"

namespace ws {

// Length of the string v points to; reports reads that may leave the object or be uninitialised.
IntVal Abs::strLen(const IExpr* e, const Val& v, int id, Loc l, State& s, bool bounded) {
  if (v.k != Val::Ptr) return IntVal::range(0, (i128)1 << 40);
  Acc a = access(e, v, 1, 1, false, id, l, s);
  if (a.t.empty() && !a.any) { s.kill(); return IntVal::bot(); }
  IntVal res = IntVal::bot();
  bool oob = false, oobSure = true, und = false;
  if (a.any) { res = IntVal::range(0, (i128)1 << 40); oobSure = false; }
  for (auto& t : a.t) {
    ObjP o = s.get(t.base);
    i128 cap = o->size.hi;
    if (t.off.isCst() && o->stride == 0 && cap <= 4096) {
      i128 off = t.off.lo, lo = -1, hi = -1;
      bool u = false;
      static Type ch = [] { Type x; x.k = TK::Int; x.size = 1; x.sgn = true; return x; }();
      i128 limit = o->size.hi;
      for (i128 k = off; k < limit; k++) {
        Val c = o->read((i64)k * 8, 8, &ch, -1);
        if (c.undef && k >= o->prefix && !(o->nulMax >= off && k <= o->nulMax)) u = true;
        if (c.k != Val::Int || c.i.contains(0)) { if (lo < 0) lo = k - off; }
        if (!c.undef && c.k == Val::Int && c.i.isCst() && c.i.lo == 0) { hi = k - off; break; }
        if (o->nulMax >= off && off == 0 && k == o->nulMax) { if (lo < 0) lo = k - off; hi = k - off; break; }
        if (c.undef && c.noValue() && lo < 0) { lo = k - off; }
      }
      und |= u;
      if (hi < 0) { oob = true; hi = limit - off - 1; if (lo >= 0) oobSure = false; }
      else oobSure = false;
      if (lo < 0) lo = 0;
      if (hi >= o->size.lo - off) oob = true;
      if (hi >= lo) res = res.join(IntVal::range(lo, std::max(lo, hi)));
    } else {
      oobSure = false;
      if (o->nulMax >= 0 && t.off.lo >= 0 && t.off.hi <= o->nulMax) {
        // a NUL at or before nulMax, but perhaps before the starting offset
        if (t.off.hi == 0) { res = res.join(IntVal::range(0, o->nulMax)); continue; }
      }
      if (o->prefix < o->size.hi) und |= (o->dflt & 1) || std::any_of(o->cells.begin(), o->cells.end(), [](const Cell& c) { return c.v.undef; });
      bool zeroTail = !(o->dflt & 5) && o->cells.empty();
      if (!zeroTail) oob = true;
      res = res.join(IntVal::range(0, std::max<i128>(0, o->size.hi - std::max<i128>(t.off.lo, 0) - 1)));
    }
  }
  if (!bounded) {
    chk(AK::OutOfBounds, id, l, !oob ? 1 : oobSure && a.t.size() == 1 ? 0 : -1, s, "the string may not be terminated inside its object");
    chk(AK::Uninit, id, l, !und ? 1 : -1, s, "the string may contain uninitialised bytes");
    if (oob && oobSure) { s.kill(); return IntVal::bot(); }
  }
  return res;
}

void Abs::builtin(const Func& f, const Instr& in, std::vector<Val>& a, State& s) {
  Loc l = in.loc;
  int id = in.id;
  Val r;
  Type* rt = f.ty->elem;
  auto done = [&](const Val& v) { if (!s.bot && in.var >= 0) setReg(in.var, v, nullptr, s); };
  auto I = [&](size_t k) { return k < a.size() && a[k].k == Val::Int ? a[k].i : IntVal::range(-((i128)1 << 63), ((i128)1 << 64) - 1); };
  auto sink = [&](size_t k, const char* what) { if (k < a.size()) chk(AK::Taint, id, l, a[k].taint ? -1 : 1, s, what); };
  auto tainted = [&](const Val& v) {
    if (v.taint) return true;
    if (v.k == Val::Ptr) for (auto& t : v.t) if (ObjP o = s.get(t.base)) for (auto& c : o->cells) if (c.v.taint) return true;
    return false;
  };
  // Region of n bytes at argument k. Returns the narrowed access.
  auto region = [&](size_t k, const IntVal& n, bool write, int tag) {
    Acc acc;
    const Val& v = a[k];
    if (v.k != Val::Ptr || n.isBot()) return acc;
    i64 lo = (i64)std::max<i128>(0, std::min<i128>(n.lo, 1 << 30));
    acc = access(in.args[k], v, lo, 1, write, id + tag, l, s);
    bool ok = true, none = !acc.any;
    std::string d;
    for (auto& t : acc.t) {
      ObjP o = s.get(t.base);
      if (t.off.hi + n.hi > o->size.lo) { ok = false; d = "up to " + str128(n.hi) + " bytes at offset " + t.off.str() + " of '" + baseName(t.base) + "' (" + o->size.str() + " bytes)"; }
      if (t.off.lo + n.lo <= o->size.hi) none = false;
    }
    if (!acc.t.empty() || acc.any) chk(AK::OutOfBounds, id + tag + 5, l, ok ? 1 : none ? 0 : -1, s, d);
    if ((acc.t.empty() && !acc.any) || (none && !ok)) s.kill();
    return acc;
  };
  auto undefIn = [&](const Acc& acc, const IntVal& n) {
    for (auto& t : acc.t) {
      ObjP o = s.get(t.base);
      if (n.hi <= 0 || t.off.hi + n.hi <= o->prefix) continue;
      if (t.off.isCst() && o->stride == 0 && n.hi <= 4096) {
        static Type by = [] { Type x; x.k = TK::Int; x.size = 1; return x; }();
        for (i128 k = std::max<i128>(t.off.lo, 0); k < t.off.lo + n.hi; k++) if (k >= o->prefix && o->read((i64)k * 8, 8, &by, -1).undef) return true;
      } else {
        if (o->dflt & 1) return true;
        for (auto& c : o->cells) if (c.v.undef) return true;
      }
    }
    return false;
  };
  auto fltTop = [&](bool n) { return Val::ofFlt(FloatVal::top(n)); };
  auto F = [&](size_t k) { return k < a.size() && a[k].k == Val::Flt ? a[k].f : FloatVal::top(); };
  switch (f.bi) {
    case BI::WsInt: case BI::WsLong: {
      IntVal lo = I(0), hi = I(1);
      r = Val::ofInt(IntVal::range(lo.lo, hi.hi).meet(IntVal::ofType(rt)));
      if (r.i.isBot()) { s.kill(); return; }
      if (!(lo.hi <= hi.lo)) s.must = false;
      return done(r);
    }
    case BI::WsDouble: {
      FloatVal lo = F(0), hi = F(1);
      if (lo.empty() || hi.empty() || !(lo.lo <= hi.hi)) { s.kill(); return; }
      if (!(lo.hi <= hi.lo)) s.must = false;
      return done(Val::ofFlt(FloatVal::range(lo.lo, hi.hi)));
    }
    case BI::WsCheck: {
      State t = s, q = s;
      assume(in.args[0], false, t);
      assume(in.args[0], true, q);
      chk(AK::Assertion, id, l, t.bot ? 1 : q.bot ? 0 : -1, s, "cannot prove " + dumpExpr(P, in.args[0]));
      bool m = s.must;
      s = q;
      if (!s.bot) s.must = m;
      return;
    }
    case BI::WsAssume: {
      State t = s;
      assume(in.args[0], false, t);
      assume(in.args[0], true, s);
      if (!t.bot && !s.bot) s.must = false;
      return;
    }
    case BI::WsTaint: r = Val::ofInt(IntVal::ofType(rt)); r.taint = true; return done(r);
    case BI::WsSink: sink(0, "argument of __wardstone_sink"); return;
    case BI::Malloc: case BI::Calloc: {
      sink(0, "allocation size");
      IntVal n = I(0);
      if (f.bi == BI::Calloc) {
        sink(1, "allocation size");
        IntVal m = iMul(I(0), I(1));
        n = iFits(m, P.unit->types.ULong) ? m : IntVal::range(0, (i128)1 << 62);
      }
      int b = allocHeap(id, n.meet(IntVal::range(0, (i128)1 << 62)), f.bi == BI::Calloc ? 2 : 1, f.bi == BI::Malloc ? in.args[0] : nullptr, s);
      r = Val::ptr(b, IntVal::cst(0));
      r.null = opt.mallocMayFail || n.hi > 16000000;
      done(r);
      if (in.var >= 0 && !s.bot) s.guards.push_back({in.var, b});
      return;
    }
    case BI::Realloc: {
      IntVal n = I(1).meet(IntVal::range(0, (i128)1 << 62));
      State fail = s;
      Val old = a[0];
      bool content = false;
      if (old.k == Val::Ptr && (!old.t.empty() || old.any)) content = true;
      State keep = s;
      if (content) { Val q = old; freePtr(q, id, l, s); if (s.bot) return; }
      int b = allocHeap(id, n, 1, nullptr, s);
      if (content) {
        Obj& o = s.edit(b);
        o.dflt = 5;
        i64 pre = -1;
        for (auto& t : old.t) if (ObjP p = keep.get(t.base)) { i64 x = (i64)std::min<i128>(p->prefix, n.lo); pre = pre < 0 ? x : std::min(pre, x); }
        if (old.null || old.any) pre = 0;
        o.prefix = std::max<i64>(0, pre);
      }
      r = Val::ptr(b, IntVal::cst(0));
      State okS = s;
      if (in.var >= 0) setReg(in.var, r, nullptr, okS);
      if (opt.mallocMayFail || n.hi > 16000000) {
        fail.must = s.must;
        if (in.var >= 0) setReg(in.var, Val::nullPtr(), nullptr, fail);
        s = okS.join(fail);
      } else s = okS;
      return;
    }
    case BI::Free: freePtr(a[0], id, l, s); return;
    case BI::Exit: case BI::Abort: exits++; s.kill(); return;
    case BI::Memcpy: case BI::Memmove: {
      IntVal n = I(2);
      sink(2, "length of a copy");
      Acc d = region(0, n, true, 10000000);
      if (s.bot) return;
      Acc q = region(1, n, false, 20000000);
      if (s.bot) return;
      if (f.bi == BI::Memcpy) {
        bool may = false;
        for (auto& x : d.t) for (auto& y : q.t) if (x.base == y.base && n.hi > 0) {
          if (x.off.lo < y.off.hi + n.hi && y.off.lo < x.off.hi + n.hi) may = true;
        }
        chk(AK::Overlap, id, l, may ? -1 : 1, s, "source and destination may overlap");
      }
      if (n.hi <= 0) return done(a[0]);
      if (n.isCst() && n.lo <= 65536) {
        Type* ty = nullptr;
        if (d.t.size() == 1 && d.t[0].base < nv && P.var(d.t[0].base).ty->size == n.lo) ty = P.var(d.t[0].base).ty;
        else if (q.t.size() == 1 && q.t[0].base < nv && P.var(q.t[0].base).ty->size == n.lo) ty = P.var(q.t[0].base).ty;
        copyObj(d, q, (i64)n.lo, ty, s);
      } else {
        bool und = undefIn(q, n), ta = false;
        for (auto& t : q.t) if (ObjP o = s.get(t.base)) for (auto& c : o->cells) ta |= c.v.taint;
        if (d.any) havocAll(s);
        for (auto& t : d.t) {
          weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + n.hi, (i128)1 << 40), s);
          Obj& o = s.edit(t.base);
          if (und) { o.dflt |= 1; for (auto& c : o.cells) c.v.undef = true; }
          else if (d.t.size() == 1 && !d.any && !o.summary && t.off.hi <= o.prefix) o.prefix = std::max(o.prefix, (i64)std::min<i128>(t.off.lo + n.lo, 1 << 30));
          if (ta) for (auto& c : o.cells) c.v.taint = true;
          if (und) lowerPrefix(t.base, t.off.lo, s);
        }
      }
      return done(a[0]);
    }
    case BI::Memset: {
      IntVal n = I(2);
      sink(2, "length of a fill");
      Acc d = region(0, n, true, 10000000);
      if (s.bot) return;
      if (d.any) havocAll(s);
      IntVal by = iWrap(I(1), P.unit->types.UChar);
      for (auto& t : d.t) {
        Obj& o = s.edit(t.base);
        bool single = d.t.size() == 1 && !d.any && !o.summary && t.off.isCst();
        if (single && t.off.lo == 0 && n.isCst() && o.size.isCst() && n.lo == o.size.lo && by.isCst()) {
          o.cells.clear();
          o.dflt = by.lo == 0 ? 2 : 4;
          o.prefix = (i64)n.lo;
          o.nulMax = by.lo == 0 && n.lo > 0 ? 0 : -1;
        } else {
          i64 oldNul = o.nulMax;
          weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + n.hi, (i128)1 << 40), s);
          Obj& w = s.edit(t.base);
          if (single && t.off.lo <= w.prefix) w.prefix = std::max(w.prefix, (i64)std::min<i128>(t.off.lo + n.lo, 1 << 30));
          if (oldNul >= 0 && by.isCst() && by.lo == 0) w.nulMax = oldNul;
          if (single && t.off.lo == 0 && n.lo > 0 && by.isCst() && by.lo == 0) w.nulMax = 0;
        }
      }
      return done(a[0]);
    }
    case BI::Memcmp: {
      IntVal n = I(2);
      Acc x = region(0, n, false, 10000000);
      if (s.bot) return;
      Acc y = region(1, n, false, 20000000);
      if (s.bot) return;
      chk(AK::Uninit, id, l, undefIn(x, n) || undefIn(y, n) ? -1 : 1, s, "compared bytes may be uninitialised");
      return done(Val::ofInt(IntVal::ofType(rt)));
    }
    case BI::Strlen: {
      IntVal n = strLen(in.args[0], a[0], id, l, s);
      if (s.bot) return;
      r = Val::ofInt(n.meet(IntVal::ofType(rt)));
      r.taint = tainted(a[0]);
      return done(r);
    }
    case BI::Strcpy: case BI::Strcat: {
      IntVal n = strLen(in.args[1], a[1], id + 20000000, l, s);
      if (s.bot) return;
      IntVal pre = IntVal::cst(0);
      if (f.bi == BI::Strcat) { pre = strLen(in.args[0], a[0], id + 30000000, l, s); if (s.bot) return; }
      IntVal tot = iAdd(n, pre);
      Acc d = region(0, iAdd(tot, IntVal::cst(1)), true, 10000000);
      if (s.bot) return;
      bool may = a[0].any || a[1].any;
      for (auto& x : d.t) for (auto& y : a[1].t) if (x.base == y.base && x.off.lo < y.off.hi + n.hi + 1 && y.off.lo < x.off.hi + tot.hi + 1) may = true;
      chk(AK::Overlap, id, l, may ? -1 : 1, s, "source and destination may overlap");
      if (d.any) havocAll(s);
      bool ta = tainted(a[1]);
      for (auto& t : d.t) {
        bool single = d.t.size() == 1 && !d.any;
        bool exact = single && t.off.isCst() && n.isCst() && pre.isCst() && a[1].t.size() == 1 && !a[1].any && a[1].t[0].off.isCst() && n.lo <= 256;
        ObjP so = exact ? s.get(a[1].t[0].base) : nullptr;
        if (exact && so && so->stride == 0 && a[1].t[0].base != t.base) {
          Acc dd, ss;
          dd.t = {{t.base, iAdd(t.off, pre)}};
          ss.t = {a[1].t[0]};
          Type* chT = P.unit->types.Char;
          for (i128 k = 0; k <= n.lo; k++) {
            Acc d1 = dd, s1 = ss;
            d1.t[0].off = iAdd(d1.t[0].off, IntVal::cst(k));
            s1.t[0].off = iAdd(s1.t[0].off, IntVal::cst(k));
            Val c = k == n.lo ? zeroOf(chT) : loadFrom(s1, nullptr, chT, -1, 0, s);
            c.undef = false;
            storeTo(d1, nullptr, chT, -1, 0, c, s);
          }
        } else {
          weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + tot.hi + 1, (i128)1 << 40), s);
          Obj& o = s.edit(t.base);
          if (single && !o.summary) {
            if (t.off.hi <= o.prefix) o.prefix = std::max(o.prefix, (i64)std::min<i128>(t.off.lo + tot.lo + 1, 1 << 30));
            if (t.off.isCst() && t.off.lo == 0 && tot.hi < (1 << 30)) o.nulMax = (i64)tot.hi;
          }
        }
        if (ta) for (auto& c : s.edit(t.base).cells) c.v.taint = true;
      }
      return done(a[0]);
    }
    case BI::Strncpy: {
      IntVal n = I(2);
      Acc d = region(0, n, true, 10000000);
      if (s.bot) return;
      // The source is read up to its NUL or n bytes.
      Acc q = access(in.args[1], a[1], n.lo > 0 ? 1 : 0, 1, false, id + 20000000, l, s);
      if (s.bot || (q.t.empty() && !q.any)) { s.kill(); return; }
      bool bad = false, und = false;
      for (auto& t : q.t) {
        ObjP o = s.get(t.base);
        bool term = o->nulMax >= 0 && t.off.hi == 0 && t.off.lo == 0;
        Val one = a[1];
        one.t = {t};
        one.null = one.any = false;
        quiet++;
        State tmp = s;
        IntVal len = strLen(in.args[1], one, id, l, tmp, true);
        quiet--;
        bool inside = len.isBot() ? false : t.off.hi + std::min(len.hi + 1, n.hi) <= o->size.lo;
        if (!term && !inside) bad = true;
        bool terminated = term || (t.off.isCst() && !len.isBot() && t.off.lo + len.hi + 1 < o->size.lo);
        IntVal span = IntVal::range(0, std::max<i128>(0, terminated && !len.isBot() ? std::min(len.hi + 1, n.hi) : n.hi));
        Acc one2;
        one2.t = {t};
        if (undefIn(one2, span) && !term) und = true;
      }
      chk(AK::OutOfBounds, id + 20000005, l, bad ? -1 : 1, s, "the source may not be terminated");
      chk(AK::Uninit, id + 20000005, l, und ? -1 : 1, s, "the source may contain uninitialised bytes");
      if (d.any) havocAll(s);
      for (auto& t : d.t) {
        weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + n.hi, (i128)1 << 40), s);
        Obj& o = s.edit(t.base);
        if (d.t.size() == 1 && !d.any && !o.summary && t.off.hi <= o.prefix) o.prefix = std::max(o.prefix, (i64)std::min<i128>(t.off.lo + n.lo, 1 << 30));
      }
      return done(a[0]);
    }
    case BI::Strcmp: case BI::Strncmp: {
      bool b = f.bi == BI::Strncmp;
      for (size_t k = 0; k < 2; k++) {
        if (b) {
          quiet++;
          State tmp = s;
          IntVal len = strLen(in.args[k], a[k], id, l, tmp, true);
          quiet--;
          Acc q = access(in.args[k], a[k], 1, 1, false, id + 10000000 * (int)(k + 1), l, s);
          if (s.bot || (q.t.empty() && !q.any)) { s.kill(); return; }
          bool bad = len.isBot(), und = false;
          for (auto& t : q.t) {
            ObjP o = s.get(t.base);
            bool term = o->nulMax >= 0 && t.off.hi == 0;
            if (!term && !len.isBot() && t.off.hi + std::min(len.hi + 1, I(2).hi) > o->size.lo) bad = true;
            Acc one;
            one.t = {t};
            if (!term && undefIn(one, IntVal::range(0, len.isBot() ? 0 : std::min(std::max<i128>(len.hi + 1, 0), o->size.hi)))) und = true;
          }
          chk(AK::OutOfBounds, id + 5 + (int)k, l, bad ? -1 : 1, s, "the string may not be terminated");
          chk(AK::Uninit, id + 5 + (int)k, l, und ? -1 : 1, s, "compared bytes may be uninitialised");
        } else {
          strLen(in.args[k], a[k], id + 10000000 * (int)(k + 1), l, s);
          if (s.bot) return;
        }
      }
      return done(Val::ofInt(IntVal::ofType(rt)));
    }
    case BI::Strchr: {
      IntVal n = strLen(in.args[0], a[0], id, l, s);
      if (s.bot) return;
      r = a[0];
      for (auto& t : r.t) t.off = iAdd(t.off, IntVal::range(0, n.hi));
      r.null = true;
      return done(r);
    }
    case BI::Printf: case BI::Fprintf: case BI::Snprintf: {
      size_t k0 = f.bi == BI::Printf ? 0 : f.bi == BI::Fprintf ? 1 : 2;
      chk(AK::Taint, id, l, tainted(a[k0]) ? -1 : 1, s, "format string");
      strLen(in.args[k0], a[k0], id + 10000000, l, s);
      if (s.bot) return;
      // The format must be a literal for its directives to be checked.
      std::string fs;
      bool known = false;
      if (a[k0].t.size() == 1 && a[k0].t[0].base < nv && P.var(a[k0].t[0].base).readOnly && a[k0].t[0].off.isCst()) {
        const Var& v = P.var(a[k0].t[0].base);
        std::string full((size_t)v.ty->size - 1, '\0');
        for (auto& it : v.init) if (it.e->k == EK::Int) full[(size_t)it.off] = (char)it.e->iv;
        if (a[k0].t[0].off.lo >= 0 && a[k0].t[0].off.lo <= (i128)full.size()) { fs = full.substr((size_t)a[k0].t[0].off.lo); known = true; }
      }
      bool mism = !known;
      size_t k = k0 + 1;
      for (size_t i = 0; known && i < fs.size() && fs[i]; i++) {
        if (fs[i] != '%') continue;
        if (++i >= fs.size()) break;
        if (fs[i] == '%') continue;
        while (i < fs.size() && std::string("-+ #0123456789.").find(fs[i]) != std::string::npos) i++;
        int lng = 0;
        while (i < fs.size() && (fs[i] == 'l' || fs[i] == 'z' || fs[i] == 'h')) { if (fs[i] != 'h') lng = 1; i++; }
        if (i >= fs.size() || k >= in.args.size()) { mism = true; break; }
        char c = fs[i];
        Type* ty = in.args[k]->ty;
        if (std::string("dicuxXo").find(c) != std::string::npos) { if (!ty->isInt() || ty->size != (lng ? 8 : 4)) mism = true; }
        else if (std::string("feEgG").find(c) != std::string::npos) { if (ty->k != TK::Float) mism = true; }
        else if (c == 's') {
          if (!ty->isPtr()) mism = true;
          else { strLen(in.args[k], a[k], id + 40000000 + (int)k * 1000000, l, s); if (s.bot) return; }
        } else if (c != 'p') mism = true;
        k++;
      }
      chk(AK::BadCall, id, l, mism ? -1 : 1, s, known ? "format does not match the arguments" : "format string is not a literal");
      if (f.bi == BI::Snprintf) {
        IntVal n = I(1);
        IntVal w = IntVal::range(n.lo > 0 ? 1 : 0, std::max<i128>(n.hi, 0));
        if (w.hi > 0) {
          // At most n bytes are written; the model assumes all of them may be.
          Acc d = region(0, w, true, 20000000);
          if (s.bot) return;
          if (d.any) havocAll(s);
          for (auto& t : d.t) {
            weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + w.hi, (i128)1 << 40), s);
            Obj& o = s.edit(t.base);
            if (d.t.size() == 1 && !d.any && !o.summary && n.lo > 0) {
              if (t.off.hi <= o.prefix) o.prefix = std::max(o.prefix, (i64)t.off.lo + 1);
              if (t.off.isCst() && t.off.lo == 0 && n.hi < (1 << 30)) o.nulMax = (i64)n.hi - 1;
            }
          }
        }
      }
      r = Val::ofInt(IntVal::range(0, rt->maxVal()));
      return done(r);
    }
    case BI::Puts: strLen(in.args[0], a[0], id, l, s); if (s.bot) return; return done(Val::ofInt(IntVal::ofType(rt)));
    case BI::Putchar: return done(Val::ofInt(IntVal::range(0, 255)));
    case BI::Getchar: r = Val::ofInt(IntVal::range(-1, 255)); r.taint = true; return done(r);
    case BI::Fgets: {
      IntVal n = I(1).meet(IntVal::range(0, P.unit->types.Int->maxVal()));
      if (n.isBot() || n.hi <= 0) return done(Val::nullPtr());
      State none = s;
      Acc d = region(0, IntVal::range(0, n.hi), true, 10000000);
      if (s.bot) return;
      if (d.any) havocAll(s);
      for (auto& t : d.t) {
        weakRegion(t.base, (i64)std::max<i128>(0, t.off.lo), (i64)std::min<i128>(t.off.hi + n.hi, (i128)1 << 40), s);
        Obj& o = s.edit(t.base);
        for (auto& c : o.cells) c.v.taint = true;
        if (o.cells.empty() && o.size.lo > 0) { Val q = topOf(P.unit->types.Char); q.taint = true; q.undef = true; if (o.size.hi <= 4096 || o.stride) o.write(0, 8, P.unit->types.Char, q); }
        if (d.t.size() == 1 && !d.any && !o.summary && t.off.isCst() && t.off.lo == 0 && n.lo > 0) {
          if (o.prefix < 1) o.prefix = 1;
          o.nulMax = (i64)n.hi - 1;
        }
      }
      if (in.var >= 0) {
        Val p = a[0];
        p.null = false;
        setReg(in.var, p, nullptr, s);
        setReg(in.var, Val::nullPtr(), nullptr, none);
      }
      none.must = s.must = false;
      s = s.join(none);
      return;
    }
    case BI::Abs: case BI::Labs: {
      IntVal v = I(0).meet(IntVal::ofType(rt));
      bool bad = v.contains(rt->minVal());
      chk(AK::Overflow, id, l, !bad ? 1 : v.isCst() ? 0 : -1, s, "absolute value of the minimum");
      if (bad && v.isCst()) { s.kill(); return; }
      IntVal p = v.meet(IntVal::range(0, rt->maxVal())), n = iNeg(v.meet(IntVal::range(-rt->maxVal(), -1)));
      r = Val::ofInt(p.join(n));
      r.taint = a[0].taint;
      return done(r);
    }
    case BI::Atoi: {
      strLen(in.args[0], a[0], id + 10000000, l, s);
      if (s.bot) return;
      chk(AK::Overflow, id, l, -1, s, "the number may not fit in int");
      r = Val::ofInt(IntVal::ofType(rt));
      r.taint = tainted(a[0]);
      return done(r);
    }
    case BI::Rand: return done(Val::ofInt(IntVal::range(0, rt->maxVal())));
    case BI::Srand: return;
    case BI::Getenv: { r.k = Val::Ptr; r.any = r.null = true; r.taint = true; return done(r); }
    case BI::System: {
      chk(AK::Taint, id, l, tainted(a[0]) ? -1 : 1, s, "command line");
      strLen(in.args[0], a[0], id + 10000000, l, s);
      if (s.bot) return;
      return done(Val::ofInt(IntVal::ofType(rt)));
    }
    case BI::Sqrt: case BI::Sqrtf: case BI::Log: {
      FloatVal x = F(0);
      bool neg = x.lo < 0 && !x.empty();
      chk(AK::FloatNan, id, l, !neg ? 1 : x.hi < 0 && !x.nan ? 0 : -1, s, "argument " + x.str() + " may be negative");
      if (f.bi == BI::Log) {
        chk(AK::FloatOverflow, id, l, x.lo <= 0 || x.hi == INFINITY ? -1 : 1, s, "logarithm of a value that may be zero");
        return done(fltTop(neg || x.nan));
      }
      if (x.empty() || x.hi < 0) { if (!x.nan) { s.kill(); return; } return done(fltTop(true)); }
      double lo = x.lo <= 0 ? 0 : std::nextafter(std::sqrt(x.lo), 0.0), hi = std::nextafter(std::sqrt(x.hi), INFINITY);
      r = Val::ofFlt(fRound(FloatVal::range(std::max(0.0, lo), hi, x.nan || neg), f.bi == BI::Sqrtf));
      if (f.bi == BI::Sqrtf) r.f.hi = std::nextafterf((float)r.f.hi, INFINITY), r.f.lo = std::max(0.0f, std::nextafterf((float)r.f.lo, 0.0f));
      if (x.lo < 0 && r.f.lo == 0) r.f.lo = -0.0;
      return done(r);
    }
    case BI::Fabs: case BI::Fabsf: {
      FloatVal x = F(0);
      if (x.empty()) return done(Val::ofFlt(x));
      double lo = x.lo <= 0 && x.hi >= 0 ? 0 : std::fmin(std::fabs(x.lo), std::fabs(x.hi));
      return done(Val::ofFlt(FloatVal::range(lo, std::fmax(std::fabs(x.lo), std::fabs(x.hi)), x.nan)));
    }
    case BI::Floor: case BI::Ceil: {
      FloatVal x = F(0);
      if (x.empty()) return done(Val::ofFlt(x));
      return done(Val::ofFlt(f.bi == BI::Floor ? FloatVal::range(std::floor(x.lo), std::floor(x.hi), x.nan) : FloatVal::range(std::ceil(x.lo), std::ceil(x.hi), x.nan)));
    }
    case BI::Sin: case BI::Cos: {
      FloatVal x = F(0);
      bool inf = !x.empty() && (std::isinf(x.lo) || std::isinf(x.hi));
      chk(AK::FloatNan, id, l, inf ? -1 : 1, s, "argument may be infinite");
      return done(Val::ofFlt(FloatVal::range(-1, 1, x.nan || inf)));
    }
    case BI::Exp: {
      FloatVal x = F(0);
      chk(AK::FloatOverflow, id, l, !x.empty() && x.hi > 709 ? -1 : 1, s, "argument " + x.str());
      return done(Val::ofFlt(FloatVal::range(0, x.hi > 709 ? INFINITY : x.hi > 0 ? std::exp(x.hi) * 1.0000001 : 1, x.nan)));
    }
    case BI::Isx: case BI::Tox: {
      IntVal v = I(0);
      chk(AK::OutOfBounds, id, l, v.lo >= -1 && v.hi <= 255 ? 1 : v.meet(IntVal::range(-1, 255)).isBot() ? 0 : -1, s, "argument " + v.str() + " outside -1..255");
      if (v.meet(IntVal::range(-1, 255)).isBot()) { s.kill(); return; }
      return done(Val::ofInt(f.bi == BI::Isx ? IntVal::range(0, 1) : IntVal::range(-1, 255)));
    }
    default: {
      // No model: anything reachable may change and the result is unknown.
      std::string n = "no model of function '" + f.name + "'; its effects are approximated by 'anything may change'";
      if (std::find(notes.begin(), notes.end(), n) == notes.end()) notes.push_back(n);
      havocAll(s);
      for (size_t k = 0; k < baseSite.size(); k++) { ObjP o = s.get(nv + nf + (int)k); if (o && o->alive == 1) s.edit(nv + nf + (int)k).alive = 2; }
      s.must = false;
      if (in.var >= 0 && rt->isScalar()) done(topOf(rt));
      else if (in.var >= 0) { Obj& o = s.edit(in.var); o.cells.clear(); o.dflt = 4; }
      return;
    }
  }
}

}  // namespace ws
