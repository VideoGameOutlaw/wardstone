// Writes the numeric part of the result as a transition system with invariants, in a
// form that checker/checker.cpp can verify without trusting the analyser.
#include "cert.hpp"

#include <algorithm>

namespace ws {

namespace {
struct Writer {
  Abs& A;
  std::string out;
  std::map<int, int> idx;  // variable -> index in the unit

  bool alarmed(int id, AK k) const { return A.alarms.count({id, (int)k}) != 0; }
  static std::string ty(const Type* t) { return t->k == TK::Bool ? "b1" : (t->sgn ? "i" : "u") + std::to_string(t->size * 8); }
  std::string claim(const IExpr* e, const State& s) {
    Val v = A.evalQ(e, s);
    IntVal i = v.k == Val::Int && !v.i.isBot() ? v.i : IntVal::ofType(e->ty);
    return "in " + str128(i.lo) + " " + str128(i.hi);
  }
  std::string expr(const IExpr* e, const State& s) {
    if (!e->ty->isInt()) return "in 0 0";
    switch (e->k) {
      case XK::Const: return "i " + str128(e->iv);
      case XK::Load:
        if (e->a->k == XK::AddrVar && idx.count(e->a->var)) {
          ObjP o = s.get(e->a->var);
          if (o && o->cells.size() == 1 && !o->cells[0].v.undef && !o->cells[0].v.noValue()) return "v " + std::to_string(idx[e->a->var]);
        }
        return claim(e, s);
      case XK::Cast: return e->a->ty->isInt() ? "c " + ty(e->ty) + " " + expr(e->a, s) : claim(e, s);
      case XK::Un: return std::string(e->op == Op::Neg ? "n " : "~ ") + ty(e->ty) + " " + (alarmed(e->id, AK::Overflow) ? "!" : ".") + " " + expr(e->a, s);
      case XK::Bin: {
        if (!e->a->ty->isInt()) return claim(e, s);
        bool al = alarmed(e->id, AK::Overflow) || alarmed(e->id, AK::DivZero) || alarmed(e->id, AK::Shift);
        return std::string("b ") + opText(e->op) + " " + ty(e->ty) + " " + (al ? "!" : ".") + " " + expr(e->a, s) + " " + expr(e->b, s);
      }
      default: return claim(e, s);
    }
  }
  // Facts that hold because an alarm was raised and execution is assumed to go on.
  void guards(const IExpr* e, const State& s) {
    if (!e) return;
    guards(e->a, s);
    guards(e->b, s);
    if (e->k == XK::Bin && e->a->ty->isInt()) {
      if ((e->op == Op::Div || e->op == Op::Mod) && alarmed(e->id, AK::DivZero)) out += "guard b != i32 . " + expr(e->b, s) + " i 0\n";
      if ((e->op == Op::Shl || e->op == Op::Shr) && alarmed(e->id, AK::Shift)) {
        out += "guard b >= i32 . " + expr(e->b, s) + " i 0\n";
        out += "guard b < i32 . " + expr(e->b, s) + " i " + std::to_string(e->ty->size * 8) + "\n";
      }
    }
    if (e->k == XK::PtrAdd && e->b && e->count >= 0 && alarmed(e->id, AK::OutOfBounds)) {
      out += "guard b >= i32 . " + expr(e->b, s) + " i 0\n";
      out += "guard b <= i32 . " + expr(e->b, s) + " i " + std::to_string(e->strict ? e->count - 1 : e->count) + "\n";
    }
  }
  void obligations(const IExpr* e, const State& s) {  // checks inside address computations
    if (!e) return;
    if (e->ty->isInt() && e->k != XK::Const && e->k != XK::Load) { out += "eval " + expr(e, s) + "\n"; return; }
    if (e->k == XK::PtrAdd && e->b && e->count >= 0 && e->b->ty->isInt())
      out += "index " + std::string(alarmed(e->id, AK::OutOfBounds) ? "!" : ".") + " " + std::to_string(e->strict ? e->count - 1 : e->count) + " " + expr(e->b, s) + "\n";
    obligations(e->a, s);
    obligations(e->b, s);
  }

  void unit(int f, const CallResult& cr, int ctx) {
    const Func& F = A.P.funcs[(size_t)f];
    idx.clear();
    std::vector<int> vars;
    auto add = [&](const std::vector<int>& vs) { for (int v : vs) if (A.linVar(v) && !idx.count(v)) { idx[v] = (int)vars.size(); vars.push_back(v); } };
    add(F.params); add(F.locals); add(F.temps);
    if (F.retVar >= 0) add({F.retVar});
    out += "unit " + F.name + "#" + std::to_string(ctx) + " " + std::to_string(F.blocks.size()) + "\n";
    for (int v : vars) out += "var " + std::to_string(idx[v]) + " " + ty(A.P.var(v).ty) + "\n";
    std::vector<State> at(F.blocks.size());
    for (auto& r : cr.recs) at[(size_t)r.block] = at[(size_t)r.block].join(r.st);
    A.curFn = f;
    A.curCtx = ctx;
    for (size_t b = 0; b < F.blocks.size(); b++) {
      State s = at[b];
      const Block& B = F.blocks[b];
      out += "block " + std::to_string(b) + " " + (s.bot ? "0" : "1") + "\n";
      if (s.bot) continue;
      std::set<int> known;
      for (int v : vars) {
        ObjP o = s.get(v);
        if (!o || o->alive != 1 || o->cells.size() != 1) continue;
        const Val& x = o->cells[0].v;
        if (x.k != Val::Int || x.undef || x.i.isBot()) continue;
        known.insert(v);
        out += "range " + std::to_string(idx[v]) + " " + str128(x.i.lo) + " " + str128(x.i.hi) + "\n";
      }
      if (s.oct) {
        auto& inf = A.info[(size_t)f];
        // Constraints are listed as the engine keeps them, so that they stay inductive.
        for (int x = 0; x < s.oct->n; x++) for (int y = x + 1; y < s.oct->n; y++) {
          const PackVar &p = inf.pack[(size_t)x], &q = inf.pack[(size_t)y];
          if (p.kind || q.kind || !known.count(p.var) || !known.count(q.var)) continue;
          for (int sx = 1; sx >= -1; sx -= 2) for (int sy = 1; sy >= -1; sy -= 2) {
            i64 c = s.oct->bound(x, sx, y, sy);
            if (c == Octagon::INF) continue;
            out += "oct " + std::to_string(sx) + " " + std::to_string(idx[p.var]) + " " + std::to_string(sy) + " " + std::to_string(idx[q.var]) + " " + std::to_string(c) + "\n";
          }
        }
        auto oc = std::make_shared<Octagon>(*s.oct);
        oc->close();
        s.oct = oc;
        A.reduceRel(s);
      }
      out += "body\n";
      for (auto& i : B.ins) {
        if (s.bot) break;
        guards(i.src, s);
        guards(i.dst, s);
        for (auto* a : i.args) guards(a, s);
        bool reg = i.k == IK::Store && i.dst->k == XK::AddrVar && i.dst->iv == 0 && idx.count(i.dst->var) && i.bfOff < 0;
        if (reg) {
          if (i.src->k == XK::Load) obligations(i.src->a, s);
          out += "set " + std::to_string(idx[i.dst->var]) + " " + expr(i.src, s) + "\n";
        } else if (i.k == IK::Store || i.k == IK::Copy || i.k == IK::Point) { obligations(i.src, s); obligations(i.dst, s); }
        else if (i.k == IK::Check || i.k == IK::Assume) {
          bool al = i.k == IK::Assume || alarmed(i.id, AK::Assertion);
          out += std::string(al ? "guard " : "prove ") + (i.src->ty->isInt() ? expr(i.src, s) : "in 0 1") + "\n";
        } else if ((i.k == IK::Begin || i.k == IK::End) && idx.count(i.var)) out += "drop " + std::to_string(idx[i.var]) + "\n";
        else if (i.k == IK::Call) {
          for (auto* a : i.args) obligations(a, s);
          BI bi = i.fn >= 0 && !A.P.funcs[(size_t)i.fn].defined ? A.P.funcs[(size_t)i.fn].bi : BI::None;
          if (bi == BI::WsCheck && i.args[0]->ty->isInt()) out += std::string(alarmed(i.id, AK::Assertion) ? "guard " : "prove ") + expr(i.args[0], s) + "\n";
          if (bi == BI::WsAssume && i.args[0]->ty->isInt()) out += "guard " + expr(i.args[0], s) + "\n";
        }
        A.exec(i, s);
        A.curFn = f;
        A.curCtx = ctx;
        if (s.bot) break;
        if (i.k == IK::Call && i.var >= 0 && idx.count(i.var)) {
          IntVal r = A.rangeOf(i.var, s);
          out += "set " + std::to_string(idx[i.var]) + " in " + str128(r.lo) + " " + str128(r.hi) + "\n";
        }
      }
      if (s.bot) { out += "stop\n"; continue; }
      if (B.cond) guards(B.cond, s);
      switch (B.term) {
        case TermK::Jump: out += "jump " + std::to_string(B.succ[0]) + "\n"; break;
        case TermK::Br: {
          bool in = B.cond->ty->isInt();
          if (!in) obligations(B.cond, s);
          // A non-integer condition is opaque, but edges the analysis found infeasible must be claimed as such.
          std::string c = in ? expr(B.cond, s) : "";
          if (!in) {
            State t = s, e = s;
            A.assume(B.cond, true, t);
            A.assume(B.cond, false, e);
            c = t.bot ? "in 0 0" : e.bot ? "in 1 1" : "in 0 1";
          }
          out += "br " + std::to_string(B.succ[0]) + " " + std::to_string(B.succ[1]) + " " + c + "\n";
          break;
        }
        case TermK::Switch:
          out += "switch " + std::to_string(B.cases.size());
          for (size_t k = 0; k < B.cases.size(); k++) out += " " + str128(B.cases[k]) + " " + std::to_string(B.succ[k]);
          out += " " + std::to_string(B.succ.back()) + " " + expr(B.cond, s) + "\n";
          break;
        default: out += "stop\n";
      }
    }
    out += "end\n";
  }
};
}  // namespace

std::string writeCertificate(const Abs& A0) {
  Abs& A = const_cast<Abs&>(A0);
  A.check = false;
  Writer w{A, "wardstone-certificate 1\n", {}};
  size_t n = A.ctxs.size();
  for (size_t c = 0; c < n; c++) {
    if (A.ctxs[c].fn == A.P.initFn || A.ctxs[c].fn < 0) continue;
    for (size_t k = 0; k < A.ctxs[c].cache.size(); k++) {
      CallResult cr = A.ctxs[c].cache[k];
      w.unit(A.ctxs[c].fn, cr, (int)c);
    }
  }
  return w.out;
}

}  // namespace ws
