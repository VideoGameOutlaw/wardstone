#include "soundness.hpp"

#include <algorithm>

namespace ws {

namespace {
struct Checker {
  const Abs& A;
  const State& s;
  const Interp& I;
  int fn;
  std::string& why;
  std::map<int, int> newest;  // allocation site -> newest object

  Checker(const Abs& a, const State& st, const Interp& in, int f, std::string& w) : A(a), s(st), I(in), fn(f), why(w) {
    newest = I.lastAlloc;
  }

  bool fail(const std::string& m) { why = m; return false; }

  std::vector<int> basesOf(int obj) const {
    const CObj& c = I.objs[(size_t)obj];
    if (c.fn >= 0) return {A.nv + c.fn};
    if (c.heap) {
      auto it = A.siteBase.find(c.site);
      if (it == A.siteBase.end()) return {};
      return {newest.at(c.site) == obj ? it->second : it->second + 1};
    }
    if (!c.alive) return {A.deadBase(), c.var};
    return {c.var};
  }

  bool valueIn(const Val& v, const CVal& c, const Type* ty) const {
    if (ty->k == TK::Float) return v.k == Val::Flt && v.f.contains(c.f);
    if (!ty->isPtr()) return v.k == Val::Int && v.i.contains(c.i);
    if (v.k != Val::Ptr) return false;
    if (v.any) return true;
    if (c.i == 0) return v.null;
    int o = Interp::pobj((u64)c.i);
    if (o < 0 || o >= (int)I.objs.size()) return false;
    for (int b : basesOf(o)) for (auto& t : v.t) if (t.base == b && t.off.contains(Interp::poff((u64)c.i))) return true;
    return false;
  }

  bool object(int base, int obj) {
    const CObj& c = I.objs[(size_t)obj];
    ObjP o = s.get(base);
    std::string nm = A.baseName(base);
    if (!o || o->alive == 0) {
      if (c.alive) return fail("'" + nm + "' exists but is dead in the abstract state");
      return true;
    }
    if (!c.alive) { if (o->alive == 1 && !o->summary) return fail("'" + nm + "' has ended but is alive in the abstract state"); return true; }
    if (!o->size.contains(c.size)) return fail("size of '" + nm + "'");
    for (i64 k = 0; k < std::min<i64>(o->prefix, c.size); k++) if (c.init[(size_t)k] != 0xFF) return fail("initialised prefix of '" + nm + "' at byte " + std::to_string(k));
    if (o->nulMax >= 0) {
      bool ok = false;
      for (i64 k = 0; k <= o->nulMax && k < c.size; k++) { if (c.init[(size_t)k] != 0xFF) break; if (c.bytes[(size_t)k] == 0) { ok = true; break; } }
      if (!ok) return fail("NUL bound of '" + nm + "'");
    }
    std::vector<bool> cov((size_t)c.size * 8, false);
    i64 reps = o->stride > 0 ? (c.size + o->stride - 1) / o->stride : 1;
    for (i64 e = 0; e < reps; e++) for (auto& cell : o->cells) {
      i64 bit = cell.off + e * o->stride * 8;
      if (bit + cell.w > c.size * 8) continue;
      for (int k = 0; k < cell.w; k++) cov[(size_t)(bit + k)] = true;
      CVal v;
      bool init;
      if (cell.w == cell.ty->size * 8 && bit % 8 == 0) init = I.readScalar(obj, bit / 8, cell.ty, -1, 0, v);
      else if (cell.ty->size * 8 >= cell.w && bit / 8 / cell.ty->size == (bit + cell.w - 1) / 8 / cell.ty->size) {
        i64 unit = bit / 8 / cell.ty->size * cell.ty->size;
        if (unit + cell.ty->size > c.size) continue;
        init = I.readScalar(obj, unit, cell.ty, (int)(bit - unit * 8), cell.w, v);
      } else continue;
      if (!init) {
        if (!cell.v.undef) return fail("'" + nm + "' bit " + std::to_string(bit) + " is uninitialised");
        continue;
      }
      if (!valueIn(cell.v, v, cell.ty)) return fail("'" + nm + "' bit " + std::to_string(bit) + " holds " + (cell.ty->k == TK::Float ? fmtDouble(v.f) : str128(v.i)) + ", abstract " + cell.v.str(A.namer()));
    }
    for (i64 b = 0; b < c.size * 8; b++) {
      if (cov[(size_t)b]) continue;
      bool ini = c.init[(size_t)(b / 8)] >> (b % 8) & 1, one = c.bytes[(size_t)(b / 8)] >> (b % 8) & 1;
      if (!ini ? !(o->dflt & 1) : one ? !(o->dflt & 4) : !(o->dflt & 6)) return fail("untracked bit " + std::to_string(b) + " of '" + nm + "' is " + (!ini ? "uninitialised" : one ? "1" : "0"));
    }
    return true;
  }

  bool run() {
    if (s.bot) return fail("unreachable");
    for (int v = 0; v < A.nv && v < (int)I.varObj.size(); v++) {
      const Var& x = A.P.var(v);
      if (!x.global && x.owner != fn) continue;
      if (x.global && x.isExtern) continue;
      int o = I.varObj[(size_t)v];
      if (o < 0) continue;
      if (A.P.isReg(v) && !I.objs[(size_t)o].alive) continue;
      if (!object(v, o)) return false;
    }
    for (size_t k = 0; k < I.objs.size(); k++) if (I.objs[k].heap) {
      for (int b : basesOf((int)k)) {
        ObjP o = s.get(b);
        if (!I.objs[k].alive && (!o || o->alive == 0)) continue;
        if (!object(b, (int)k)) return false;
      }
    }
    auto& inf = A.info[(size_t)fn];
    auto value = [&](int var, i128& out) {
      int o = I.varObj[(size_t)var];
      if (o < 0 || !I.objs[(size_t)o].alive) return false;
      CVal v;
      if (!I.readScalar(o, 0, A.P.var(var).ty, -1, 0, v)) return false;
      out = v.i;
      return true;
    };
    auto dimName = [&](int q) {
      auto& p = inf.pack[(size_t)q / 2];
      return p.kind ? (p.kind == 1 ? "prefix of " : "size of ") + A.baseName(p.base) : A.P.var(p.var).name;
    };
    if (s.oct) {
      if (s.oct->bottom) return fail("octagon is empty");
      int N = 2 * s.oct->n;
      std::vector<i128> val((size_t)s.oct->n, 0);
      std::vector<bool> known((size_t)s.oct->n, false);
      for (size_t k = 0; k < inf.pack.size(); k++) if (inf.pack[k].kind == 0) known[k] = value(inf.pack[k].var, val[k]);
      // Ghosts: lower bounds of the number of initialised leading elements and of the element count.
      for (size_t k = 0; k < inf.pack.size(); k++) if (inf.pack[k].kind) {
        auto& g = inf.pack[k];
        int o = -1;
        if (g.base < A.nv) o = I.varObj[(size_t)g.base];
        else for (size_t q = 0; q < I.objs.size(); q++) if (I.objs[q].heap && basesOf((int)q) == std::vector<int>{g.base}) o = (int)q;
        if (o < 0 || !I.objs[(size_t)o].alive) continue;
        const CObj& c = I.objs[(size_t)o];
        i64 n = c.size / g.unit;
        if (g.kind == 1) {
          i64 m = 0;
          while (m < n * g.unit && c.init[(size_t)m] == 0xFF) m++;
          n = m / g.unit;
        }
        known[k] = true;
        val[k] = n;
      }
      auto upperGhost = [&](int q, bool positive) { return inf.pack[(size_t)q / 2].kind && positive; };
      for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        if (upperGhost(i, i % 2 == 0) || upperGhost(j, j % 2 == 1)) continue;
        if (!known[(size_t)i / 2] || !known[(size_t)j / 2] || s.oct->at(i, j) == Octagon::INF) continue;
        i128 a = val[(size_t)i / 2] * (i % 2 ? -1 : 1), b = val[(size_t)j / 2] * (j % 2 ? -1 : 1);
        if (a - b > s.oct->at(i, j)) return fail("octagon constraint between '" + dimName(i) + "' and '" + dimName(j) + "'");
      }
    }
    if (s.poly) {
      std::vector<i128> val;
      bool all = true;
      for (int v : inf.polyVars) { i128 x = 0; all = all && value(v, x); val.push_back(x); }
      try { if (all && !s.poly->contains(val)) return fail("polyhedron"); } catch (PolyOverflow&) {}
    }
    return true;
  }
};
}  // namespace

bool inside(const Abs& A, const State& s, const Interp& I, int fn, std::string& why) {
  Checker c(A, s, I, fn, why);
  return c.run();
}

RunEnd checkRun(const Abs& A, const std::vector<i128>& inputs, const std::vector<int>& mallocFails, SoundReport& r, size_t maxSteps) {
  Interp I(A.P);
  I.inputs = inputs;
  I.mallocFails = mallocFails;
  I.maxSteps = maxSteps;
  size_t seen = 0, before = r.violations.size();
  I.onBlock = [&](int f, int b) {
    if (r.violations.size() > before || f == A.P.initFn) return;
    if (++seen > 400 && seen % 37) return;
    r.blocks++;
    auto it = A.inv.find({f, b});
    std::string why = "block has no invariant";
    if (it != A.inv.end()) for (auto& s : it->second) if (inside(A, s, I, f, why)) return;
    r.violations.push_back("state outside the invariant of " + A.P.funcs[(size_t)f].name + " b" + std::to_string(b) + " (line " + std::to_string(A.P.funcs[(size_t)f].blocks[(size_t)b].loc.line) + "): " + why);
  };
  RunEnd e = I.run();
  r.runs++;
  if (e == RunEnd::Error || (e == RunEnd::Returned && I.err.kind == AK::Leak)) {
    r.errors++;
    bool hit = false, any = false, necessary = false;
    for (auto& [k, a] : A.alarms) {
      if (a.kind != I.err.kind) continue;
      if (I.err.kind == AK::Leak || a.loc == I.err.loc) hit = true;
      if (a.loc == I.err.loc && I.err.kind != AK::Leak) {
        any = true;
        bool fits = !a.spurious;
        if (a.fn == A.P.mainFn) for (auto& n : a.inputNeed) for (auto& u : I.used) if (u.loc == n.first && !n.second.contains(u.value)) fits = false;
        necessary |= fits;
      }
    }
    if (any && !necessary) r.violations.push_back(std::string("necessary condition excludes a failing run: ") + akName(I.err.kind) + " at " + A.P.locStr(I.err.loc));
    if (hit) r.covered++;
    else r.violations.push_back(std::string("no alarm for ") + akName(I.err.kind) + " at " + A.P.locStr(I.err.loc) + " " + I.err.detail);
  }
  if (e == RunEnd::Returned || e == RunEnd::Exited || e == RunEnd::Aborted)
    for (auto& [k, a] : A.alarms) if (a.definite) {
      if (a.kind == AK::Leak && e == RunEnd::Returned && I.err.kind == AK::Leak) continue;
      r.violations.push_back(std::string("definite alarm ") + akName(a.kind) + " at " + A.P.locStr(a.loc) + " but the run ended normally");
    }
  return e;
}

}  // namespace ws
