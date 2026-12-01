#include "search.hpp"

#include <algorithm>
#include <deque>
#include "fuzzgen.hpp"

namespace ws {

namespace {
struct Entry { std::vector<i128> in; std::vector<int> fails; };
}

SearchResult searchWitnesses(Abs& A, size_t budget, u64 seed) {
  SearchResult res;
  Rng rng(seed);
  std::set<i128> dict{0, 1, -1, 2};
  for (auto& e : A.P.exprs) if (e->k == XK::Const && e->ty->isInt()) for (int d = -1; d <= 1; d++) dict.insert(e->iv + d);
  // Bounds of the necessary conditions are good places to look.
  for (auto& [k, a] : A.alarms) for (i128 w : a.witness) dict.insert(w);
  std::vector<i128> dv(dict.begin(), dict.end());
  std::set<std::pair<int, int>> edges;
  std::set<std::vector<i128>> tried;
  std::vector<Entry> corpus;
  std::vector<InputUse> dom;
  size_t open = 0;
  for (auto& [k, a] : A.alarms) open += a.kind != AK::Unreachable && a.kind != AK::NoTermination && a.kind != AK::Taint && a.kind != AK::Unsequenced;

  auto attempt = [&](const Entry& e) {
    if (res.runs >= budget || open == 0) return;
    std::vector<i128> key = e.in;
    key.push_back(-99);
    for (int f : e.fails) key.push_back(f);
    if (!tried.insert(key).second) return;
    Interp I(A.P);
    I.inputs = e.in;
    I.mallocFails = e.fails;
    I.maxSteps = 100000;
    int pf = -1, pb = -1;
    bool fresh = false;
    I.onBlock = [&](int f, int b) {
      int id = f * 4096 + b;
      fresh |= edges.insert({pf * 4096 + pb, id}).second;
      pf = f; pb = b;
    };
    RunEnd r = I.run();
    res.runs++;
    if (I.used.size() > dom.size()) dom = I.used;
    if (fresh || corpus.empty()) {
      Entry keep = e;
      keep.in.clear();
      for (auto& u : I.used) keep.in.push_back(u.value);
      corpus.push_back(keep);
    }
    if (r == RunEnd::Error || (r == RunEnd::Returned && I.err.kind == AK::Leak)) {
      for (auto& [k, a] : A.alarms) {
        if (a.kind != I.err.kind || a.witnessed || !(a.kind == AK::Leak || a.loc == I.err.loc)) continue;
        a.witnessed = true;
        a.witness.clear();
        for (auto& u : I.used) a.witness.push_back(u.value);
        for (int f : e.fails) a.path.push_back("witness: allocation number " + std::to_string(f) + " returns NULL");
        a.facts.push_back("witness inputs:" + [&] { std::string s; for (auto& u : I.used) s += " " + str128(u.value); return s.empty() ? std::string(" none needed") : s; }());
        open--;
        res.witnessed++;
      }
    }
  };

  attempt({});
  for (int f = 0; f < 3; f++) attempt({{}, {f}});
  // Interval splitting: bisect the box of the first inputs, trying corners and centres.
  struct Box { std::vector<std::pair<i128, i128>> d; };
  std::deque<Box> boxes;
  Box root;
  for (size_t k = 0; k < dom.size() && k < 6; k++) root.d.push_back({dom[k].lo, dom[k].hi});
  if (!root.d.empty()) boxes.push_back(root);
  size_t splits = 0;
  while (!boxes.empty() && splits++ < 200 && res.runs < budget / 2) {
    Box b = boxes.front();
    boxes.pop_front();
    Entry lo, hi, mid;
    for (auto& x : b.d) { lo.in.push_back(x.first); hi.in.push_back(x.second); mid.in.push_back(x.first + (x.second - x.first) / 2); }
    attempt(lo);
    attempt(hi);
    attempt(mid);
    size_t w = 0;
    for (size_t k = 1; k < b.d.size(); k++) if (b.d[k].second - b.d[k].first > b.d[w].second - b.d[w].first) w = k;
    if (b.d[w].first >= b.d[w].second) continue;
    i128 m = mid.in[w];
    Box l = b, r = b;
    l.d[w].second = m;
    r.d[w].first = m + 1;
    boxes.push_back(l);
    boxes.push_back(r);
  }
  // Then mutate the executions that reached something new.
  size_t stale = 0;
  while (res.runs < budget && open > 0 && !corpus.empty() && !dom.empty() && stale < 4000) {
    Entry e = corpus[(size_t)rng.below((int)corpus.size())];
    size_t before = res.runs;
    e.in.resize(std::max(e.in.size(), std::min<size_t>(dom.size(), 64)), 0);
    int n = 1 + rng.below(3);
    for (int k = 0; k < n; k++) {
      size_t p = (size_t)rng.below((int)e.in.size());
      i128 lo = p < dom.size() ? dom[p].lo : -100, hi = p < dom.size() ? dom[p].hi : 100;
      i128 v;
      switch (rng.below(5)) {
        case 0: v = rng.chance(50) ? lo : hi; break;
        case 1: case 2: v = dv[(size_t)rng.below((int)dv.size())]; break;
        case 3: v = e.in[p] + rng.below(5) - 2; break;
        default: v = lo + (i128)(rng.next() >> 1) % (hi - lo + 1);
      }
      e.in[p] = std::max(lo, std::min(hi, v));
    }
    if (rng.chance(10)) e.fails = {rng.below(4)};
    attempt(e);
    stale = res.runs == before ? stale + 1 : 0;
  }
  std::set<int> blocks;
  for (auto& x : edges) blocks.insert(x.second);
  res.coveredBlocks = blocks.size();
  return res;
}

bool replay(const Program& P, const Alarm& a) {
  Interp I(P);
  I.inputs = a.witness;
  for (auto& s : a.path) {
    const std::string tag = "witness: allocation number ";
    if (s.compare(0, tag.size(), tag) == 0) I.mallocFails.push_back(atoi(s.c_str() + tag.size()));
  }
  RunEnd r = I.run();
  return (r == RunEnd::Error || r == RunEnd::Returned) && I.err.kind == a.kind && (a.kind == AK::Leak || I.err.loc == a.loc);
}

void explainPath(const Abs& A, Alarm& a) {
  if (a.fn < 0 || a.block < 0) return;
  const Func& F = A.P.funcs[(size_t)a.fn];
  std::vector<int> prev(F.blocks.size(), -2);
  std::deque<int> q{0};
  prev[0] = -1;
  while (!q.empty()) {
    int b = q.front();
    q.pop_front();
    if (b == a.block) break;
    for (int t : F.blocks[(size_t)b].succ) if (prev[(size_t)t] == -2 && A.inv.count({a.fn, t})) { prev[(size_t)t] = b; q.push_back(t); }
  }
  if (prev[(size_t)a.block] == -2) return;
  std::vector<int> path;
  for (int b = a.block; b >= 0; b = prev[(size_t)b]) path.push_back(b);
  std::reverse(path.begin(), path.end());
  for (size_t k = 0; k + 1 < path.size(); k++) {
    const Block& B = F.blocks[(size_t)path[k]];
    if (B.term == TermK::Br) a.path.push_back("line " + std::to_string(B.tloc.line) + ": " + dumpExpr(A.P, B.cond) + " is " + (B.succ[0] == path[k + 1] ? "true" : "false"));
    else if (B.term == TermK::Switch) {
      for (size_t c = 0; c < B.succ.size(); c++) if (B.succ[c] == path[k + 1]) { a.path.push_back("line " + std::to_string(B.tloc.line) + ": switch takes " + (c < B.cases.size() ? "case " + str128(B.cases[c]) : "default")); break; }
    }
  }
}

}  // namespace ws
