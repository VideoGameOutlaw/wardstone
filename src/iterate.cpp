// Weak topological ordering and the iteration strategy: partitioned states, loop
// unrolling, delayed widening with thresholds, and checked narrowing.
#include <algorithm>
#include "analyzer.hpp"
#include "iter.hpp"

namespace ws {

// Bourdoncle's algorithm.
void buildWto(const Func& F, FuncInfo& I) {
  size_t n = F.blocks.size();
  std::vector<int> dfn(n, 0), stack;
  int num = 0;
  const int DONE = 1 << 30;
  std::vector<FuncInfo::Elem> out;
  std::function<int(int, std::vector<FuncInfo::Elem>&)> visit;
  std::function<FuncInfo::Elem(int)> component = [&](int v) {
    FuncInfo::Elem e{v, true, {}};
    std::vector<FuncInfo::Elem> part;
    for (int w : F.blocks[(size_t)v].succ) if (dfn[(size_t)w] == 0) visit(w, part);
    std::reverse(part.begin(), part.end());
    e.body = part;
    return e;
  };
  visit = [&](int v, std::vector<FuncInfo::Elem>& part) -> int {
    stack.push_back(v);
    int head = dfn[(size_t)v] = ++num;
    bool loop = false;
    for (int w : F.blocks[(size_t)v].succ) {
      int m = dfn[(size_t)w] == 0 ? visit(w, part) : dfn[(size_t)w];
      if (m <= head) { head = m; loop = true; }
    }
    if (head == dfn[(size_t)v]) {
      dfn[(size_t)v] = DONE;
      int e = stack.back();
      stack.pop_back();
      if (loop) {
        while (e != v) { dfn[(size_t)e] = 0; e = stack.back(); stack.pop_back(); }
        part.push_back(component(v));
      } else part.push_back({v, false, {}});
    }
    return head;
  };
  visit(0, out);
  std::reverse(out.begin(), out.end());
  I.wto = out;
}

namespace {
using Part = std::vector<std::pair<std::string, State>>;

struct Runner {
  Abs& A;
  int f;
  const Func& F;
  FuncInfo& I;
  std::vector<Part> in;   // one per block, the last for the return
  std::vector<Rec>& log;
  std::vector<int> perBlock;
  std::vector<int>& endless;
  int decided = 400;      // unrolled iterations left for loops whose condition is decided
  int nest = 0;

  std::string keyOf(const State& s) const {
    std::string k;
    for (int v : I.flagVars) {
      ObjP o = s.get(v);
      if (o && o->alive && o->cells.size() == 1 && o->cells[0].v.k == Val::Int && o->cells[0].v.i.isCst() && !o->cells[0].v.undef) k += str128(o->cells[0].v.i.lo) + ";";
      else k += "*;";
    }
    return k;
  }
  void joinInto(Part& p, const std::string& k0, const State& s) const {
    if (s.bot) return;
    std::string k = p.size() == 1 && p[0].first == "+" ? "+" : k0;
    for (auto& x : p) if (x.first == k) { x.second = x.second.join(s); return; }
    if (p.size() >= 6) {
      State j = s;
      for (auto& x : p) j = j.join(x.second);
      p.clear();
      p.push_back({"+", j});
      return;
    }
    p.push_back({k, s});
    std::sort(p.begin(), p.end(), [](auto& a, auto& b) { return a.first < b.first; });
  }
  void joinPart(Part& p, const Part& q) const { for (auto& x : q) joinInto(p, x.first, x.second); }
  static bool leqPart(const Part& a, const Part& b) {
    for (auto& x : a) {
      bool ok = false;
      for (auto& y : b) if ((y.first == x.first || y.first == "+") && x.second.leq(y.second)) { ok = true; break; }
      if (!ok) return false;
    }
    return true;
  }
  void push(int b, const State& s) { if (!s.bot) joinInto(in[(size_t)b], keyOf(s), s); }

  void block(int b, State s) {
    if (s.bot) return;
    if (perBlock[(size_t)b] < 40) { log.push_back({b, s}); perBlock[(size_t)b]++; }
    else for (size_t k = log.size(); k-- > 0;) if (log[k].block == b) { log[k].st = log[k].st.join(s); break; }
    A.curFn = f;
    A.curBlock = b;
    const Block& B = F.blocks[(size_t)b];
    for (auto& i : B.ins) { A.exec(i, s); if (s.bot) return; }
    A.curFn = f;
    if (B.term == TermK::Jump) { push(B.succ[0], s); return; }
    if (B.term == TermK::Ret) { A.flushGhosts(s); push((int)F.blocks.size(), s); return; }
    if (B.term == TermK::Stop) return;
    A.curCond = B.cond;
    Val v = A.eval(B.cond, s);
    if (v.noValue() || s.bot) return;
    if (B.term == TermK::Br) {
      State t = s, e = s;
      A.assume(B.cond, true, t);
      A.assume(B.cond, false, e);
      if (!t.bot && !e.bot) t.must = e.must = false;
      push(B.succ[0], t);
      push(B.succ[1], e);
      return;
    }
    // switch
    State d = s;
    size_t feasible = 0;
    std::vector<std::pair<int, State>> outs;
    IExpr c;
    for (size_t k = 0; k < B.cases.size(); k++) {
      c = IExpr();
      c.k = XK::Const;
      c.ty = B.cond->ty;
      c.iv = B.cases[k];
      State q = s;
      A.assumeCmp(Op::Eq, B.cond, &c, q);
      if (!d.bot) A.assumeCmp(Op::Ne, B.cond, &c, d);
      if (!q.bot) { outs.push_back({B.succ[k], q}); feasible++; }
    }
    if (!d.bot) { outs.push_back({B.succ.back(), d}); feasible++; }
    for (auto& o : outs) { if (feasible > 1) o.second.must = false; push(o.first, o.second); }
  }

  void blocksOf(const FuncInfo::Elem& e, std::set<int>& s) const {
    s.insert(e.block);
    for (auto& x : e.body) blocksOf(x, s);
  }

  void visit(const FuncInfo::Elem& e) {
    if (e.isComp) component(e);
    else {
      Part p;
      p.swap(in[(size_t)e.block]);
      for (auto& x : p) block(e.block, x.second);
    }
  }

  // One pass over the loop body starting from the given head states.
  Part body(const FuncInfo::Elem& e, const Part& head) {
    for (auto& x : head) {
      State s = x.second;
      if (s.oct) {
        auto oc = std::make_shared<Octagon>(*s.oct);
        oc->close();
        s.oct = oc;
        A.curFn = f;
        A.reduceRel(s);
      }
      block(e.block, s);
    }
    for (auto& x : e.body) visit(x);
    Part back;
    back.swap(in[(size_t)e.block]);
    return back;
  }

  void component(const FuncInfo::Elem& e) {
    size_t h = (size_t)e.block;
    Part cur;
    cur.swap(in[h]);
    if (cur.empty()) return;
    std::set<int> inside;
    blocksOf(e, inside);
    std::set<int> exitSet{(int)F.blocks.size()};
    for (int b : inside) for (int t : F.blocks[(size_t)b].succ) if (!inside.count(t)) exitSet.insert(t);
    std::vector<int> exits(exitSet.begin(), exitSet.end());
    size_t exitsBefore = A.exits;
    auto sizes = [&] { size_t n = 0; for (int x : exits) n += in[(size_t)x].size(); return n; };
    bool anyExit = false;
    nest++;
    for (int u = 0; A.opt.unroll > 0; u++) {
      std::vector<Part> snap;
      for (int x : exits) { snap.push_back({}); snap.back().swap(in[(size_t)x]); }
      Part next = body(e, cur);
      bool left = sizes() > 0;
      anyExit |= left;
      for (size_t k = 0; k < exits.size(); k++) { Part p; p.swap(snap[k]); joinPart(p, in[(size_t)exits[k]]); in[(size_t)exits[k]] = p; }
      cur = next;
      if (cur.empty()) { nest--; return; }
      if (u + 1 >= A.opt.unroll) {
        if (left || u > 64 || decided <= 0) break;
        decided -= nest > 1 ? 4 : 1;
      }
    }
    auto snapshot = [&] { std::vector<Part> s; for (int x : exits) s.push_back(in[(size_t)x]); return s; };
    auto restore = [&](const std::vector<Part>& s) { for (size_t k = 0; k < exits.size(); k++) in[(size_t)exits[k]] = s[k]; };
    const std::vector<Part> base = snapshot();
    const size_t mark = log.size();
    const std::vector<int> markPer = perBlock;
    auto rewind = [&] { restore(base); log.resize(mark); perBlock = markPer; };
    // log entries merged in place past the cap stay merged: that only makes records larger
    Part X = cur, N;
    for (int it = 0;; it++) {
      A.iterations++;
      Part back = body(e, X);
      N = cur;
      joinPart(N, back);
      if (leqPart(N, X)) break;
      rewind();
      Part Y;
      for (auto& n : N) {
        const State* old = nullptr;
        for (auto& x : X) if (x.first == n.first) old = &x.second;
        if (!old && X.size() == 1 && X[0].first == "+") old = &X[0].second;
        if (!old) { joinInto(Y, n.first, n.second); continue; }
        State j = it < A.opt.widenDelay ? old->join(n.second) : old->widen(n.second, it < 10 ? A.thr : it < 20 ? A.thrFew : std::vector<i128>{}, it > 30);
        joinInto(Y, n.first, j);
      }
      for (auto& x : X) { bool in2 = false; for (auto& n : N) in2 |= n.first == x.first; if (!in2) joinInto(Y, x.first, x.second); }
      X = Y;
      if (it > 120) throw std::runtime_error("a loop did not stabilise");
    }
    for (int k = 0; k < A.opt.narrow; k++) {
      if (leqPart(X, N)) break;
      auto exitsGood = snapshot();
      std::vector<Rec> logGood(log.begin() + (long)mark, log.end());
      std::vector<int> perGood = perBlock;
      rewind();
      Part Z = N;
      Part back = body(e, Z);
      Part M = cur;
      joinPart(M, back);
      if (!leqPart(M, Z)) {
        restore(exitsGood);
        log.resize(mark);
        log.insert(log.end(), logGood.begin(), logGood.end());
        perBlock = perGood;
        break;
      }
      X = Z;
      N = M;
    }
    nest--;
    bool outNow = false;
    for (size_t k = 0; k < exits.size(); k++) {
      const Part& p = in[(size_t)exits[k]];
      if (p.size() != base[k].size()) outNow = true;
      else for (size_t q = 0; q < p.size(); q++) if (!p[q].second.leq(base[k][q].second)) outNow = true;
    }
    if (!anyExit && !outNow && A.exits == exitsBefore && base.size() && sizes() == 0) endless.push_back(e.block);
  }
};
}  // namespace

State Abs::runBody(int f, const State& entry, std::vector<Rec>& recs, std::vector<int>& endless) {
  const Func& F = P.funcs[(size_t)f];
  FuncInfo& I = info[(size_t)f];
  Runner R{*this, f, F, I, {}, recs, std::vector<int>(F.blocks.size(), 0), endless, 400, 0};
  R.in.resize(F.blocks.size() + 1);
  int saveFn = curFn, saveB = curBlock;
  curFn = f;
  R.push(0, entry);
  for (auto& e : I.wto) R.visit(e);
  State out;
  for (auto& x : R.in.back()) out = out.bot ? x.second : out.join(x.second);
  curFn = saveFn;
  curBlock = saveB;
  return out;
}

}  // namespace ws
