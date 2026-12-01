// Backward abstract interpretation inside one function: over-approximates the states
// from which the alarm can still be reached and fail. Every state is a subset of the
// forward invariant at the same point, so loops need no separate widening bound.
#include <algorithm>
#include "search.hpp"

namespace ws {

namespace {
const IExpr* findNode(const IExpr* e, int id) {
  if (!e || e->id == id) return e;
  if (auto* x = findNode(e->a, id)) return x;
  return findNode(e->b, id);
}

struct Back {
  Abs& A;
  Alarm& al;
  const Func& F;
  std::vector<State> fwd;                          // entry state of each block
  std::vector<State> need;                         // necessary entry state
  std::vector<std::vector<State>> before;          // forward state before each instruction, then at the end
  std::vector<int> ints;
  std::map<int, std::pair<Loc, IntVal>> inputs;    // instruction -> necessary range of the input
  std::map<int, IntVal> inputFull;

  Back(Abs& a, Alarm& x) : A(a), al(x), F(a.P.funcs[(size_t)x.fn]) {}

  void meetAll(State& s, const State& b, int except) {
    if (s.bot) return;
    if (b.bot) { s.kill(); return; }
    for (int v : ints) {
      if (v == except) continue;
      ObjP p = s.get(v), q = b.get(v);
      if (!p || !q || p == q || p->cells.size() != 1 || q->cells.size() != 1) continue;
      if (p->cells[0].v.k != Val::Int || q->cells[0].v.k != Val::Int) continue;
      IntVal m = p->cells[0].v.i.meet(q->cells[0].v.i);
      if (m.isBot()) { if (!p->cells[0].v.undef) { s.kill(); return; } continue; }
      if (m == p->cells[0].v.i) continue;
      s.edit(v).cells[0].v.i = m;
    }
  }

  // Necessary state before the block from the necessary state after it.
  State through(size_t b, State after, size_t upto) {
    const Block& B = F.blocks[b];
    for (size_t k = upto; k-- > 0;) {
      if (after.bot) return after;
      const Instr& i = B.ins[k];
      State pre = before[b][k];
      if (pre.bot) return pre;
      int x = -1;
      if (i.k == IK::Store && i.dst->k == XK::AddrVar && i.dst->iv == 0 && A.P.isReg(i.dst->var)) x = i.dst->var;
      if (i.k == IK::Call || i.k == IK::Begin || i.k == IK::End) x = i.var;
      Val want;
      if (x >= 0) if (ObjP q = after.get(x)) if (q->cells.size() == 1) want = q->cells[0].v;
      meetAll(pre, after, x);
      if (!pre.bot && i.k == IK::Store && x >= 0 && want.k == Val::Int && A.P.var(x).ty->isInt()) A.refine(i.src, want, pre);
      if (i.k == IK::Call && x >= 0 && i.fn >= 0 && want.k == Val::Int && (A.P.funcs[(size_t)i.fn].bi == BI::WsInt || A.P.funcs[(size_t)i.fn].bi == BI::WsLong)) {
        auto it = inputs.find(i.id);
        if (it == inputs.end()) inputs[i.id] = {i.loc, want.i}; else it->second.second = it->second.second.join(want.i);
      }
      if ((i.k == IK::Check || i.k == IK::Assume) && !pre.bot) A.assume(i.src, true, pre);
      after = pre;
    }
    return after;
  }

  State failing(const IExpr* cond, State s) {
    const IExpr* n = findNode(cond, al.id);
    switch (al.kind) {
      case AK::Assertion: if (cond) A.assume(cond, false, s); return s;
      case AK::DivZero:
        if (n && n->k == XK::Bin && n->b->ty->isInt()) A.assume(n->b, false, s);
        return s;
      case AK::NullDeref:
        if (n && n->k == XK::Load) A.assume(n->a, false, s);
        return s;
      case AK::OutOfBounds:
        if (n && n->k == XK::PtrAdd && n->count >= 0 && n->b) {
          State lo = s, hi = s;
          A.refine(n->b, Val::ofInt(IntVal::range(n->b->ty->minVal(), -1)), lo);
          A.refine(n->b, Val::ofInt(IntVal::range(n->strict ? n->count : n->count + 1, n->b->ty->maxVal())), hi);
          return lo.join(hi);
        }
        return s;
      case AK::Overflow:
        if (n && n->k == XK::Bin && (n->op == Op::Add || n->op == Op::Sub) && n->ty->sgn) {
          Val a = A.evalQ(n->a, s), b = A.evalQ(n->b, s);
          if (a.k != Val::Int || b.k != Val::Int || a.i.isBot() || b.i.isBot()) return s;
          IntVal y = n->op == Op::Sub ? iNeg(b.i) : b.i;
          const i128 H = (i128)1 << 80;
          State up = s, dn = s;
          IntVal na = IntVal::range(n->ty->maxVal() + 1 - y.hi, H), nb = IntVal::range(n->ty->maxVal() + 1 - a.i.hi, H);
          if (a.i.meet(na).isBot()) up.kill(); else { A.refine(n->a, Val::ofInt(a.i.meet(na)), up); if (!up.bot) A.refine(n->b, Val::ofInt(n->op == Op::Sub ? iNeg(nb) : nb), up); }
          na = IntVal::range(-H, n->ty->minVal() - 1 - y.lo); nb = IntVal::range(-H, n->ty->minVal() - 1 - a.i.lo);
          if (a.i.meet(na).isBot()) dn.kill(); else { A.refine(n->a, Val::ofInt(a.i.meet(na)), dn); if (!dn.bot) A.refine(n->b, Val::ofInt(n->op == Op::Sub ? iNeg(nb) : nb), dn); }
          return up.join(dn);
        }
        return s;
      default: return s;
    }
  }

  void run() {
    size_t n = F.blocks.size();
    A.quiet++;
    A.curFn = al.fn;
    for (int v : F.params) if (A.linVar(v)) ints.push_back(v);
    for (int v : F.locals) if (A.linVar(v)) ints.push_back(v);
    for (int v : F.temps) if (A.linVar(v)) ints.push_back(v);
    fwd.resize(n);
    need.resize(n);
    before.resize(n);
    for (size_t b = 0; b < n; b++) {
      auto it = A.inv.find({al.fn, (int)b});
      if (it == A.inv.end()) continue;
      for (auto& s : it->second) fwd[b] = fwd[b].join(s);
      State s = fwd[b];
      if (s.oct) { auto oc = std::make_shared<Octagon>(*s.oct); oc->close(); s.oct = oc; }
      for (auto& i : F.blocks[b].ins) {
        before[b].push_back(s);
        if (!s.bot && i.k == IK::Call && i.fn >= 0 && A.P.funcs[(size_t)i.fn].defined) {
          // Callee effects are not replayed: memory is already over-approximated by later records.
          A.havocAll(s);
          if (i.var >= 0 && A.P.var(i.var).ty->isScalar()) A.setReg(i.var, topOf(A.P.var(i.var).ty), nullptr, s);
        } else if (!s.bot && i.k == IK::Call && i.fn < 0) {
          A.havocAll(s);
          if (i.var >= 0 && A.P.var(i.var).ty->isScalar()) A.setReg(i.var, topOf(A.P.var(i.var).ty), nullptr, s);
        } else A.exec(i, s);
      }
      before[b].push_back(s);
    }
    // the failing instruction
    size_t b0 = (size_t)al.block, k0 = F.blocks[b0].ins.size();
    const IExpr* cond = F.blocks[b0].cond;
    bool located = findNode(cond, al.id) != nullptr;
    for (size_t k = 0; k < F.blocks[b0].ins.size(); k++) {
      const Instr& i = F.blocks[b0].ins[k];
      const IExpr* hit = nullptr;
      if (findNode(i.src, al.id)) hit = i.src;
      else if (findNode(i.dst, al.id)) hit = i.dst;
      for (auto* a : i.args) if (findNode(a, al.id)) hit = a;
      if (i.id == al.id || (i.id % 1000000000 == al.id % 1000000000) || (i.k == IK::Call && i.loc == al.loc && !hit)) { located = true; k0 = k; cond = i.k == IK::Check ? i.src : !i.args.empty() ? i.args[0] : i.dst ? i.dst : i.src; break; }
      if (hit) { located = true; k0 = k; cond = hit; break; }
    }
    if (!located || before[b0].size() <= k0) { A.quiet--; return; }
    State bad = failing(cond, before[b0][k0]);
    std::vector<int> visits(n, 0);
    State start = through(b0, bad, k0);
    need[b0] = start;
    std::vector<std::vector<int>> pred(n);
    for (size_t b = 0; b < n; b++) for (int t : F.blocks[b].succ) pred[(size_t)t].push_back((int)b);
    std::set<int> work;
    if (!start.bot) for (int p : pred[b0]) work.insert(p);
    while (!work.empty()) {
      size_t b = (size_t)*work.begin();
      work.erase(work.begin());
      if (before[b].empty()) continue;
      const Block& B = F.blocks[b];
      State out;
      for (size_t k = 0; k < B.succ.size(); k++) {
        const State& t = need[(size_t)B.succ[k]];
        if (t.bot) continue;
        State s = before[b].back();
        if (s.bot) continue;
        meetAll(s, t, -1);
        if (B.term == TermK::Br) A.assume(B.cond, k == 0, s);
        out = out.join(s);
      }
      State in = through(b, out, B.ins.size());
      if (b == b0) in = in.join(start);
      if (++visits[b] > 6) in = fwd[b];
      if (in.leq(need[b])) continue;
      need[b] = need[b].join(in);
      for (int p : pred[b]) work.insert(p);
    }
    State e = need[0];
    if (!e.bot) for (int v : F.params) if (A.linVar(v)) {
      IntVal x = A.rangeOf(v, e), f = A.rangeOf(v, fwd[0]);
      if (!(x == f)) al.precond.push_back("on entry to " + F.name + ": " + A.P.var(v).name + " in " + x.str() + " (of " + f.str() + ")");
    }
    if (!e.bot) for (auto& [id, r] : inputs) al.inputNeed.push_back(r), al.precond.push_back("input at line " + std::to_string(r.first.line) + " in " + r.second.str());
    al.spurious = e.bot;
    if (e.bot) al.precond.push_back("the backward analysis finds no failing run: the alarm is spurious");
    if (!e.bot) for (auto& [id, r] : inputs) { al.witness.push_back(r.second.lo); al.witness.push_back(r.second.hi); }
    A.quiet--;
  }
};
}  // namespace

void necessaryConditions(Abs& A, Alarm& a) {
  if (a.fn < 0 || a.block < 0 || a.kind == AK::Unreachable || a.kind == AK::NoTermination || a.kind == AK::Leak || a.kind == AK::Taint || a.kind == AK::Unsequenced) return;
  if (A.P.funcs[(size_t)a.fn].blocks.size() > 400 || A.P.funcs[(size_t)a.fn].recursive) return;
  bool chk = A.check;
  A.check = false;
  int fn = A.curFn;
  Back(A, a).run();
  A.curFn = fn;
  A.check = chk;
}

}  // namespace ws
