// Calls, contexts and the per-function fixpoint iteration.
#include <algorithm>
#include "analyzer.hpp"
#include "iter.hpp"

namespace ws {

Abs::Abs(const Program& p, const Options& o) : P(p), opt(o) {
  nv = (int)P.unit->vars.size();
  nf = (int)P.funcs.size();
  info.resize((size_t)nf);
  rsum.resize((size_t)nf);
  summaryCtx.assign((size_t)nf, -1);
  // allocation sites
  std::map<int, int> retSite;
  for (auto& f : P.funcs) for (auto& b : f.blocks) for (auto& i : b.ins) if (i.k == IK::Call) {
    BI bi = i.fn >= 0 && !P.funcs[(size_t)i.fn].defined ? P.funcs[(size_t)i.fn].bi : BI::None;
    bool ind = i.fn < 0;
    if (bi == BI::Malloc || bi == BI::Calloc || bi == BI::Realloc || ind) {
      siteBase[i.id] = nv + nf + (int)baseSite.size();
      baseSite.push_back(i.id);
      baseSite.push_back(i.id);
      siteLoc.push_back(i.loc);
      siteLoc.push_back(i.loc);
      if (i.var >= 0) retSite[i.var] = i.id;
    }
  }
  for (auto& e : P.exprs)
    if (e->k == XK::Cast && e->ty->isPtr() && e->ty->elem->size > 0 && e->ty->elem->k != TK::Void && e->ty->elem->k != TK::Func && e->a->k == XK::Load && e->a->a->k == XK::AddrVar) {
      auto it = retSite.find(e->a->a->var);
      if (it != retSite.end()) siteElem[it->second] = e->ty->elem->size;
    }
  // widening thresholds
  std::set<i128> t{0, 1, -1};
  for (int w : {7, 8, 15, 16, 31, 32, 63}) { t.insert(pow2(w) - 1); t.insert(-pow2(w)); t.insert(pow2(w)); }
  if (opt.thresholds) for (auto& e : P.exprs) if (e->k == XK::Const && e->ty->isInt()) for (int d = -1; d <= 1; d++) t.insert(e->iv + d);
  if (t.size() > 400) { std::set<i128> s2; int k = 0, step = (int)t.size() / 300 + 1; for (i128 x : t) if (k++ % step == 0) s2.insert(x); t = s2; }
  thr.assign(t.begin(), t.end());
  for (int w : {7, 8, 15, 16, 31, 32, 63}) { thrFew.push_back(pow2(w) - 1); thrFew.push_back(-pow2(w)); }
  thrFew.push_back(0);
  for (int f = 0; f < nf; f++) if (P.funcs[(size_t)f].defined) buildInfo(f);
}

std::string Abs::baseName(int b) const {
  if (b < nv) return P.var(b).name;
  if (b < nv + nf) return P.funcs[(size_t)(b - nv)].name;
  int k = b - nv - nf;
  if (k >= (int)baseSite.size()) return "a variable out of scope";
  return "heap@" + std::to_string(siteLoc[(size_t)k].line) + (k % 2 ? "(older)" : "");
}

void Abs::buildInfo(int f) {
  const Func& F = P.funcs[(size_t)f];
  FuncInfo& I = info[(size_t)f];
  std::map<int, int> score, polyScore;
  std::map<int, std::set<i128>> flagVals;
  std::set<int> notFlag, inCond;
  std::vector<PackVar> ghosts;
  std::function<void(const IExpr*, bool)> walk = [&](const IExpr* e, bool hot) {
    if (!e) return;
    if (e->k == XK::Load && e->a->k == XK::AddrVar && linVar(e->a->var)) { if (hot) score[e->a->var]++; inCond.insert(e->a->var); return; }
    if (e->k == XK::PtrAdd) {
      walk(e->a, false);
      walk(e->b, true);
      const IExpr* q = e->a;
      if (e->b && e->b->k != XK::Const && q->k == XK::AddrVar && q->iv == 0 && q->var >= 0 && !P.var(q->var).global && P.var(q->var).ty->k == TK::Array && P.var(q->var).ty->elem->isScalar() && P.var(q->var).owner == f) {
        PackVar g;
        g.base = q->var; g.kind = 1; g.unit = e->scale;
        bool dup = false;
        for (auto& x : ghosts) dup |= x.base == g.base;
        if (!dup) ghosts.push_back(g);
      }
      return;
    }
    bool h = hot || (e->k == XK::Bin && e->op >= Op::Lt);
    if (e->k == XK::Bin && e->op == Op::Mul && hot && (e->a->k == XK::Const || e->b->k == XK::Const)) {
      const IExpr* x = e->a->k == XK::Const ? e->b : e->a;
      while (x->k == XK::Cast) x = x->a;
      if (x->k == XK::Load && x->a->k == XK::AddrVar && linVar(x->a->var)) polyScore[x->a->var] += 3;
    }
    walk(e->a, h);
    walk(e->b, h);
  };
  std::function<int(const IExpr*, std::set<int>&)> terms = [&](const IExpr* e, std::set<int>& vs) -> int {
    if (!e) return 0;
    if (e->k == XK::Load) { if (e->a->k == XK::AddrVar && linVar(e->a->var)) vs.insert(e->a->var); return 0; }
    int coef = e->k == XK::Bin && e->op == Op::Mul && (e->a->k == XK::Const || e->b->k == XK::Const) ? 1 : 0;
    return coef + terms(e->a, vs) + terms(e->b, vs);
  };
  for (auto& b : F.blocks) {
    for (auto& i : b.ins) {
      walk(i.src, i.k == IK::Check || i.k == IK::Assume);
      walk(i.dst, false);
      for (size_t k = 0; k < i.args.size(); k++) walk(i.args[k], i.fn >= 0 && (P.funcs[(size_t)i.fn].bi == BI::WsCheck || P.funcs[(size_t)i.fn].bi == BI::WsAssume || P.funcs[(size_t)i.fn].bi == BI::Malloc));
      if (i.k == IK::Store && i.dst->k == XK::AddrVar && P.isReg(i.dst->var)) {
        if (i.src->k == XK::Const && i.src->ty->isInt()) flagVals[i.dst->var].insert(i.src->iv); else notFlag.insert(i.dst->var);
        if (linVar(i.dst->var)) {
          std::set<int> vs;
          int c = terms(i.src, vs);
          if (!P.var(i.dst->var).temp && (vs.size() >= 2 || (c && vs.size() >= 1))) { polyScore[i.dst->var] += 2; for (int v : vs) if (!P.var(v).temp) polyScore[v]++; }
          if (vs.size() == 1 && *vs.begin() == i.dst->var && !P.var(i.dst->var).temp) polyScore[i.dst->var]++;
        }
      }
      if (i.k == IK::Call && i.var >= 0) notFlag.insert(i.var);
      if (siteBase.count(i.id) && siteElem.count(i.id)) {
        PackVar g;
        g.base = siteBase.at(i.id);
        g.unit = siteElem.at(i.id);
        g.kind = 1;
        ghosts.push_back(g);
        g.kind = 2;
        ghosts.push_back(g);
      }
    }
    walk(b.cond, true);
  }
  for (int p : F.params) notFlag.insert(p);
  if (opt.octagons) {
    std::vector<std::pair<int, int>> rank;
    for (auto& [v, n] : score) if (!P.var(v).temp) rank.push_back({-n, v});
    std::sort(rank.begin(), rank.end());
    if (rank.size() > 14) rank.resize(14);
    if (rank.size() + ghosts.size() > 22 && rank.size() < 22) ghosts.resize(22 - rank.size());
    std::sort(rank.begin(), rank.end(), [](auto& a, auto& b) { return a.second < b.second; });
    for (auto& r : rank) { I.octOf[r.second] = (int)I.pack.size(); PackVar q; q.var = r.second; I.pack.push_back(q); }
    for (auto& g : ghosts) { (g.kind == 1 ? I.prefOf : I.sizeOf)[g.base] = (int)I.pack.size(); I.pack.push_back(g); }
  }
  if (opt.polyhedra && !polyScore.empty()) {
    std::vector<std::pair<int, int>> rank;
    for (auto& [v, n] : polyScore) rank.push_back({-n, v});
    std::sort(rank.begin(), rank.end());
    if (rank.size() > 4) rank.resize(4);
    if (rank.size() >= 2) for (auto& r : rank) { I.polyOf[r.second] = (int)I.polyVars.size(); I.polyVars.push_back(r.second); }
  }
  if (opt.partition) for (auto& [v, vals] : flagVals) if (!notFlag.count(v) && !P.var(v).temp && vals.size() >= 2 && vals.size() <= 3 && inCond.count(v) && I.flagVars.size() < 2 && F.retVar != v) I.flagVars.push_back(v);
  buildWto(F, I);
}

void Abs::prepareFrame(int f, State& s) {
  const Func& F = P.funcs[(size_t)f];
  auto& I = info[(size_t)f];
  s.sym.clear();
  s.guards.clear();
  s.oct = I.pack.empty() ? nullptr : std::make_shared<Octagon>((int)I.pack.size());
  if (s.oct) {
    auto oc = std::make_shared<Octagon>(*s.oct);
    for (size_t k = 0; k < I.pack.size(); k++) if (I.pack[k].kind) oc->setRange((int)k, 0, 0);
    s.oct = oc;
  }
  s.poly = I.polyVars.empty() ? nullptr : std::make_shared<Poly>((int)I.polyVars.size());
  for (int v : F.locals) if (!F.recursive || P.isReg(v)) s.set(v, nullptr);
  auto fresh = [&](int v) {
    if (F.recursive && !P.isReg(v)) { int save = curFn; curFn = f; beginVar(v, s); curFn = save; return; }
    s.set(v, std::make_shared<Obj>(freshObj(v)));
  };
  for (int v : F.temps) fresh(v);
  if (F.retVar >= 0) fresh(F.retVar);
}

State Abs::callFunction(int f, State s, const std::vector<Val>& args, int site, Loc l) {
  const Func& F = P.funcs[(size_t)f];
  if (curFn >= 0) flushGhosts(s);
  State pre = s;
  int callerFn = curFn, callerBlock = curBlock, callerCtx = curCtx;
  const IExpr* callerCond = curCond;
  // Parameters are evaluated in the caller and stored in the callee's frame.
  std::vector<std::pair<int, Acc>> aggs;
  for (size_t k = 0; k < args.size() && k < F.params.size(); k++) {
    int v = F.params[k];
    Type* ty = P.var(v).ty;
    if (ty->k == TK::Struct) {
      Acc a = access(nullptr, args[k], ty->size, ty->align, false, site + 50000000 + (int)k, l, s);
      if (a.t.empty() && !a.any) { s.kill(); return s; }
      aggs.push_back({v, a});
    }
  }
  State in = s;
  prepareFrame(f, in);
  curFn = f;
  for (auto& [v, a] : aggs) {
    beginVar(v, in);
    Acc d;
    d.t = {{v, IntVal::cst(0)}};
    // The source may be the parameter itself in a recursive call; copyObj reads before writing.
    copyObj(d, a, P.var(v).ty->size, P.var(v).ty, in);
  }
  for (size_t k = 0; k < args.size() && k < F.params.size(); k++) {
    int v = F.params[k];
    if (P.var(v).ty->k == TK::Struct) continue;
    if (P.isReg(v)) {
      setReg(v, args[k], nullptr, in);
      continue;
    }
    beginVar(v, in);
    Acc d;
    d.t = {{v, IntVal::cst(0)}};
    storeTo(d, nullptr, P.var(v).ty, -1, 0, args[k], in);
  }
  if (in.bot) { curFn = callerFn; return in; }

  // A call can allocate again at a site whose most recent block a register of the caller points to; that block is
  // one of the older ones then. `after` is the register in the callee's exit state, where pointers follow the
  // renaming: it tells which of the two bases are possible. Without it both are.
  auto afterAllocations = [&](const ObjP& p, const ObjP& after) -> ObjP {
    if (!p) return p;
    auto isRecent = [&](const Tgt& t) { return t.base >= nv + nf && t.base < deadBase() && (t.base - nv - nf) % 2 == 0; };
    bool any = false;
    for (auto& c : p->cells) if (c.v.k == Val::Ptr) for (auto& t : c.v.t) any |= isRecent(t);
    if (!any) return p;
    auto q = std::make_shared<Obj>(*p);
    for (auto& c : q->cells) {
      if (c.v.k != Val::Ptr) continue;
      const Val* w = nullptr;
      if (after) for (auto& x : after->cells) if (x.off == c.off && x.w == c.w && x.v.k == Val::Ptr) w = &x.v;
      auto possible = [&](int b) {
        if (!w || w->any) return true;
        for (auto& t : w->t) if (t.base == b) return true;
        return false;
      };
      std::map<int, IntVal> t;
      auto put = [&](int b, const IntVal& off) { auto r = t.emplace(b, off); if (!r.second) r.first->second = r.first->second.join(off); };
      for (auto& x : c.v.t) {
        if (!isRecent(x)) { put(x.base, x.off); continue; }
        bool stays = possible(x.base), moves = possible(x.base + 1);
        if (stays || !moves) put(x.base, x.off);
        if (moves) put(x.base + 1, x.off);
      }
      c.v.t.clear();
      for (auto& [b, off] : t) c.v.t.push_back({b, off});
    }
    return q;
  };

  auto leave = [&](State out) {
    curFn = callerFn; curBlock = callerBlock; curCtx = callerCtx; curCond = callerCond;
    retVal = Val();
    if (out.bot) return out;
    if (F.retVar >= 0 && P.var(F.retVar).ty->isScalar()) if (ObjP o = out.get(F.retVar)) retVal = o->read(0, (int)P.var(F.retVar).ty->size * 8, P.var(F.retVar).ty, -1);
    auto drop = [&](int v) {
      if (F.recursive && !P.isReg(v)) {
        ObjP p = pre.get(v), o = out.get(v);
        if (p && p->alive != 0) { if (o && o->alive != 2) out.edit(v).alive = 2; else if (!o) { out.set(v, p); havocObj(v, out, true); out.edit(v).alive = 2; } return; }
        if (o) { Obj d; d.alive = 0; d.size = o->size; out.set(v, std::make_shared<Obj>(d)); renameBase(v, deadBase(), out); }
        return;
      }
      ObjP o = out.get(v);
      if (!o) return;
      if (P.isReg(v)) out.set(v, nullptr);
      else { Obj d; d.alive = 0; d.size = o->size; out.set(v, std::make_shared<Obj>(d)); renameBase(v, deadBase(), out); }
    };
    for (int v : F.params) drop(v);
    for (int v : F.locals) drop(v);
    for (int v : F.temps) drop(v);
    // The structure result is copied by the caller first, so retVar stays until then.
    if (F.retVar >= 0 && P.isReg(F.retVar)) out.set(F.retVar, nullptr);
    // The caller's own variables are exactly as it left them, or at least still alive.
    if (callerFn >= 0) {
      const Func& C = P.funcs[(size_t)callerFn];
      auto back = [&](int v) {
        ObjP p = pre.get(v);
        if (P.isReg(v)) { if (ObjP o = out.get(v); o != p) out.set(v, afterAllocations(p, C.recursive ? nullptr : o)); return; }
        if (!p || p->alive != 1) return;
        ObjP o = out.get(v);
        if (!o || o->alive == 0) { out.set(v, p); havocObj(v, out, true); out.edit(v).prefix = 0; }
        else if (o->alive != 1) out.edit(v).alive = 1;
      };
      for (int v : C.params) back(v);
      for (int v : C.locals) back(v);
      for (int v : C.temps) back(v);
      if (C.retVar >= 0) back(C.retVar);
      out.oct = pre.oct;
      out.poly = pre.poly;
      out.sym = pre.sym;
      out.guards = C.recursive ? std::vector<std::pair<int, int>>{} : pre.guards;
      // A callee may have copied uninitialised bytes into an array whose initialised prefix the caller tracks.
      if (out.oct) for (auto& [base, g] : info[(size_t)callerFn].prefOf) {
        ObjP o = out.get(base);
        if (!o || !o->lowered) continue;
        auto oc = std::make_shared<Octagon>(*out.oct);
        oc->forget(g);
        oc->setRange(g, 0, Octagon::INF);
        out.oct = oc;
      }
      if (C.recursive && out.oct) {
        auto oc = std::make_shared<Octagon>(*out.oct);
        for (size_t k = 0; k < info[(size_t)callerFn].pack.size(); k++) if (info[(size_t)callerFn].pack[k].kind) oc->forget((int)k);
        out.oct = oc;
      }
    }
    out.must = out.must && pre.must;
    return out;
  };

  stack.push_back({f, l});
  RecSummary& R = rsum[(size_t)f];
  if (F.recursive) {
    if (R.active) {
      if (!in.leq(R.entry)) { R.entry = R.entry.widen(R.entry.join(in), R.grown++ < 12 ? thr : thrFew, false); R.changed = true; }
      State x = R.exit;
      x.must = false;
      stack.pop_back();
      return leave(x);
    }
    R = RecSummary();
    R.active = true;
    R.entry = in;
    R.exit = State();
    std::vector<Rec> recs;
    std::vector<int> endless;
    bool saveCheck = check;
    check = false;
    int rounds = 0;
    do {
      R.changed = false;
      recs.clear();
      endless.clear();
      curCtx = -1;
      State e = R.entry;
      if (e.oct) { auto oc = std::make_shared<Octagon>(*e.oct); oc->close(); e.oct = oc; }
      State out = runBody(f, e, recs, endless);
      out.must = false;
      if (!out.leq(R.exit)) { R.exit = rounds < 2 ? R.exit.join(out) : R.exit.widen(R.exit.join(out), rounds < 16 ? thr : thrFew, rounds > 30); R.changed = true; }
      if (++rounds > 100) throw std::runtime_error("recursion summary did not stabilise");
    } while (R.changed);
    check = saveCheck;
    if (check) checkBody(f, recs, endless);
    R.active = false;
    State x = R.exit;
    x.must = false;
    stack.pop_back();
    return leave(x);
  }

  // Context: one per call string, or one summary per function once there are too many.
  int c;
  auto key = std::make_pair(site, f);
  if (callerCtx >= 0 && ctxs[(size_t)callerCtx].child.count(key)) c = ctxs[(size_t)callerCtx].child[key];
  else if ((int)ctxs.size() < opt.maxContexts && callerCtx >= 0) {
    c = (int)ctxs.size();
    ctxs.emplace_back();
    ctxs.back().fn = f; ctxs.back().parent = callerCtx; ctxs.back().site = site;
    ctxs[(size_t)callerCtx].child[key] = c;
  } else {
    if (summaryCtx[(size_t)f] < 0) { summaryCtx[(size_t)f] = (int)ctxs.size(); ctxs.emplace_back(); ctxs.back().fn = f; }
    c = summaryCtx[(size_t)f];
  }
  curCtx = c;
  int hit = -1;
  {
    auto& cache = ctxs[(size_t)c].cache;
    for (size_t k = 0; k < cache.size() && hit < 0; k++) if (cache[k].entry.must == in.must && in.leq(cache[k].entry) && cache[k].entry.leq(in)) hit = (int)k;
    if (hit < 0 && ((int)cache.size() >= opt.cacheSize || summaryCtx[(size_t)f] == c)) for (size_t k = 0; k < cache.size() && hit < 0; k++) if (in.leq(cache[k].entry)) hit = (int)k;
  }
  if (hit < 0) {
    CallResult cr;
    auto& cache = ctxs[(size_t)c].cache;
    bool full = (int)cache.size() >= opt.cacheSize || (summaryCtx[(size_t)f] == c && !cache.empty());
    cr.entry = in;
    if (full) {
      CallResult& last = cache.back();
      State j = last.entry.join(in);
      if (last.entry.leq(j) && !in.leq(last.entry)) j = last.entry.widen(j, thr, false);
      if (j.oct) { auto oc = std::make_shared<Octagon>(*j.oct); oc->close(); j.oct = oc; }
      cr.entry = j;
    }
    bool saveCheck = check;
    check = false;
    cr.exit = runBody(f, cr.entry, cr.recs, cr.endless);
    check = saveCheck;
    auto& cache2 = ctxs[(size_t)c].cache;
    if (full) { cache2.back() = std::move(cr); hit = (int)cache2.size() - 1; }
    else { cache2.push_back(std::move(cr)); hit = (int)cache2.size() - 1; }
  }
  State out = ctxs[(size_t)c].cache[(size_t)hit].exit;
  if (check && !ctxs[(size_t)c].cache[(size_t)hit].checked) {
    ctxs[(size_t)c].cache[(size_t)hit].checked = true;
    std::vector<Rec> recs = ctxs[(size_t)c].cache[(size_t)hit].recs;
    std::vector<int> en = ctxs[(size_t)c].cache[(size_t)hit].endless;
    curCtx = c;
    curFn = f;
    checkBody(f, recs, en);
  }
  stack.pop_back();
  return leave(out);
}

void Abs::checkBody(int f, const std::vector<Rec>& recs, const std::vector<int>& endless) {
  const Func& F = P.funcs[(size_t)f];
  int ctx = curCtx;
  for (auto& r : recs) {
    auto& v = inv[{f, r.block}];
    if (v.size() < 64) v.push_back(r.st);
    else v.back() = v.back().join(r.st);
  }
  for (auto& r : recs) {
    State s = r.st;
    if (s.bot) continue;
    curFn = f;
    curBlock = r.block;
    curCtx = ctx;
    const Block& B = F.blocks[(size_t)r.block];
    for (auto& i : B.ins) { exec(i, s); if (s.bot) break; }
    if (s.bot || !B.cond) continue;
    curCond = B.cond;
    eval(B.cond, s);
  }
  for (int b : endless) {
    curFn = f;
    curBlock = b;
    curCond = nullptr;
    auto key = std::make_pair(-(f * 100000 + b) - 1, (int)AK::NoTermination);
    if (alarms.count(key)) continue;
    Alarm a;
    a.kind = AK::NoTermination; a.loc = F.blocks[(size_t)b].loc; a.fn = f; a.block = b;
    a.detail = "every path from this loop head returns to it";
    alarms[key] = a;
  }
}

void Abs::callInstr(const Instr& i, State& s) {
  std::vector<int> targets;
  if (i.fn >= 0) targets.push_back(i.fn);
  else {
    Val p = eval(i.fnp, s);
    if (p.noValue()) { s.kill(); return; }
    curCond = i.fnp;
    bool bad = p.any;
    for (auto& t : p.t) {
      int f = t.base - nv;
      if (f < 0 || f >= nf || !t.off.contains(0) || !sameType(P.funcs[(size_t)f].ty, i.fnp->ty->elem)) { bad = true; continue; }
      if (!t.off.isCst()) bad = true;
      targets.push_back(f);
    }
    chk(AK::NullDeref, i.id, i.loc, !p.null ? 1 : targets.empty() && !bad ? 0 : -1, s, "the function pointer may be NULL");
    chk(AK::BadCall, i.id, i.loc, !bad ? 1 : targets.empty() && !p.null && !p.any ? 0 : -1, s, "the pointer may not refer to a function of this type");
    if (p.any) {
      std::string n = "call through an unknown function pointer at " + P.locStr(i.loc) + " is not followed";
      if (std::find(notes.begin(), notes.end(), n) == notes.end()) notes.push_back(n);
      havocAll(s);
    }
    if (targets.empty()) { if (!p.any) { s.kill(); return; } if (i.var >= 0 && P.var(i.var).ty->isScalar()) setReg(i.var, topOf(P.var(i.var).ty), nullptr, s); return; }
  }
  std::vector<Val> a;
  for (auto* x : i.args) {
    Val v = eval(x, s);
    if (v.noValue() || s.bot) { s.kill(); return; }
    a.push_back(v);
  }
  State in = s, out;
  bool multi = targets.size() > 1;
  for (int f : targets) {
    const Func& F = P.funcs[(size_t)f];
    State q = in;
    if (multi) q.must = false;
    if (!F.defined) builtin(F, i, a, q);
    else {
      if (a.size() != F.params.size()) { chk(AK::BadCall, i.id, i.loc, -1, q, "wrong number of arguments"); continue; }
      q = callFunction(f, q, a, i.id, i.loc);
      if (!q.bot && i.var >= 0) {
        if (P.var(i.var).ty->isScalar()) {
          Val v = retVal;
          chk(AK::MissingReturn, i.id, i.loc, !v.undef ? 1 : v.noValue() ? 0 : -1, q, "'" + F.name + "' may end without returning a value");
          v.undef = false;
          if (v.noValue()) q.kill(); else setReg(i.var, v, nullptr, q);
        } else if (ObjP r = q.get(F.retVar)) {
          auto n = std::make_shared<Obj>(*r);
          n->alive = 1;
          ObjP cur = q.get(i.var);
          if (cur && cur->summary) { n = std::make_shared<Obj>(*joinObj(cur, n, nullptr)); n->summary = true; }
          q.set(i.var, n);
        }
      }
      if (!q.bot && F.retVar >= 0 && !P.isReg(F.retVar) && !F.recursive) q.set(F.retVar, nullptr);
    }
    out = out.bot ? q : out.join(q);
  }
  s = out;
}

void Abs::seedGlobals(State& s) {
  s.bot = false;
  s.must = true;
  for (auto& v : P.unit->vars) if (v->global) {
    Obj o = freshObj(v->id);
    o.size = IntVal::cst(std::max<i64>(v->ty->size, 1));
    o.dflt = v->isExtern ? 4 : 2;
    o.prefix = v->ty->size;
    if (!v->isExtern) o.nulMax = 0;
    if (v->readOnly) o.stride = 0;
    s.set(v->id, std::make_shared<Obj>(o));
  }
}

void Abs::run() {
  State s;
  seedGlobals(s);
  int mainIdx = -1;
  for (auto& f : P.funcs) if (f.name == opt.entry && f.defined) mainIdx = f.idx;
  if (mainIdx < 0) throw CompileError(Loc{0, 1, 1}, "no definition of entry function '" + opt.entry + "'");
  ctxs.emplace_back();
  ctxs.back().fn = P.initFn;
  curCtx = 0;
  curFn = P.initFn;
  std::vector<Rec> recs;
  std::vector<int> en;
  prepareFrame(P.initFn, s);
  s = runBody(P.initFn, s, recs, en);
  if (s.bot) throw CompileError(Loc{0, 1, 1}, "global initialisers cannot be evaluated");
  const Func& M = P.funcs[(size_t)mainIdx];
  std::vector<Val> args;
  for (int p : M.params) {
    if (P.var(p).ty->k == TK::Struct) throw CompileError(M.loc, "entry function takes a structure");
    Val v = topOf(P.var(p).ty);
    v.taint = true;
    args.push_back(v);
  }
  if (M.name == "main" && args.size() == 2 && args[0].k == Val::Int) { args[0].i = IntVal::range(0, P.unit->types.Int->maxVal()); args[1].null = false; }
  curFn = -1;
  curCtx = 0;
  stack.clear();
  // First pass with checks off stabilises every context; the second reports.
  callFunction(mainIdx, s, args, 0, M.loc);
  check = true;
  stack.clear();
  State out = callFunction(mainIdx, s, args, 0, M.loc);
  finalState = out;
  if (!out.bot && opt.leaks) for (size_t k = 0; k < baseSite.size(); k++) {
    int b = nv + nf + (int)k;
    ObjP o = out.get(b);
    auto key = std::make_pair(baseSite[k], (int)AK::Leak);
    if (!o || o->alive == 0) { if (!checks.count(key)) { checks[key].loc = siteLoc[k]; checks[key].status |= 1; } continue; }
    checks[key].loc = siteLoc[k];
    checks[key].status |= 2;
    Alarm& a = alarms[key];
    a.kind = AK::Leak; a.loc = siteLoc[k]; a.id = baseSite[k];
    a.definite = a.definite || (o->alive == 1 && !o->summary && out.must);
    a.detail = "memory allocated here is " + std::string(o->alive == 1 ? "" : "possibly ") + "still allocated when the program ends";
    a.fn = -1;
  }
  for (auto& h : P.unit->hazards) {
    Alarm a;
    a.kind = AK::Unsequenced; a.loc = h.loc; a.detail = "unsequenced modification and access of '" + h.what + "'";
    alarms[{-(h.loc.file * 1000000 + h.loc.line * 1000 + h.loc.col) - 100000000, (int)AK::Unsequenced}] = a;
  }
  // Blocks never reached inside functions that are reached.
  std::set<int> reached;
  for (auto& [k, v] : inv) reached.insert(k.first);
  for (int f : reached) {
    const Func& F = P.funcs[(size_t)f];
    if (f == P.initFn) continue;
    for (size_t b = 0; b < F.blocks.size(); b++) {
      if (inv.count({f, (int)b}) || F.blocks[b].ins.empty()) continue;
      bool src = false;
      for (auto& i : F.blocks[b].ins) src |= i.k != IK::End && i.k != IK::Begin;
      if (!src) continue;
      Alarm a;
      a.kind = AK::Unreachable; a.loc = F.blocks[b].ins[0].loc; a.fn = f; a.block = (int)b;
      alarms[{-(f * 100000 + (int)b) - 500000000, (int)AK::Unreachable}] = a;
    }
  }
}

}  // namespace ws
