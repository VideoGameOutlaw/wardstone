#include <algorithm>
#include <functional>
#include "lower.hpp"

namespace ws {

void Lower::initVar(Var* v, bool begin) {
  if (begin) emit(IK::Begin, v->loc).var = v->id;
  if (v->ty->isAgg() && !(v->init.size() == 1 && v->init[0].ty->k == TK::Struct && v->init[0].off == 0 && v->init[0].ty->size == v->ty->size))
    emit(IK::Zero, v->loc).var = v->id;
  for (auto& it : v->init) {
    IExpr* a = addrVar(v->id, it.e->loc);
    a->iv = it.off;
    a->ty = U.types.ptr(it.ty);
    if (it.ty->k == TK::Struct) {
      IExpr* s = agg(it.e);
      Instr& i = emit(IK::Copy, it.e->loc);
      i.dst = a; i.src = s; i.ty = it.ty;
    } else store(a, value(it.e), it.ty, it.e->loc, it.bfOff, it.bfW);
  }
}

void Lower::endTo(size_t n, Loc l) {
  for (size_t i = active.size(); i > n; i--) emit(IK::End, l).var = active[i-1];
}

// Lifetime changes along a jump that leaves and enters scopes.
void Lower::fix(int block, const std::vector<int>& from, const std::vector<int>& to, Loc l) {
  int save = B;
  B = block;
  for (int v : from) if (std::find(to.begin(), to.end(), v) == to.end()) emit(IK::End, l).var = v;
  for (int v : to) if (std::find(from.begin(), from.end(), v) == from.end()) emit(IK::Begin, l).var = v;
  B = save;
}

void Lower::stmt(Stmt* s) {
  if (!s) return;
  switch (s->k) {
    case SK::Empty: return;
    case SK::Compound: {
      size_t n = active.size();
      for (Stmt* x : s->body) stmt(x);
      endTo(n, s->loc);
      active.resize(n);
      return;
    }
    case SK::Decl:
      for (Var* v : s->decls) {
        F->locals.push_back(v->id);
        active.push_back(v->id);
        if (v->hasInit) initVar(v, true);
        else emit(IK::Begin, v->loc).var = v->id;
      }
      return;
    case SK::Expr: effect(s->e); return;
    case SK::Assert: emit(IK::Check, s->loc).src = value(s->e); return;
    case SK::Assume: emit(IK::Assume, s->loc).src = value(s->e); return;
    case SK::If: {
      int t = newBlock(s->s1->loc), f = newBlock(s->s2 ? s->s2->loc : s->loc), j = s->s2 ? newBlock(s->loc) : f;
      cond(s->e, t, f);
      setBlock(t); stmt(s->s1); jump(j, s->loc);
      if (s->s2) { setBlock(f); stmt(s->s2); jump(j, s->loc); }
      setBlock(j);
      return;
    }
    case SK::While: {
      int h = newBlock(s->loc), b = newBlock(s->s1->loc), x = newBlock(s->loc);
      jump(h, s->loc);
      setBlock(h); cond(s->e, b, x);
      targets.push_back({x, h, active.size()});
      setBlock(b); stmt(s->s1); jump(h, s->loc);
      targets.pop_back();
      setBlock(x);
      return;
    }
    case SK::Do: {
      int b = newBlock(s->s1->loc), c = newBlock(s->loc), x = newBlock(s->loc);
      jump(b, s->loc);
      targets.push_back({x, c, active.size()});
      setBlock(b); stmt(s->s1); jump(c, s->loc);
      targets.pop_back();
      setBlock(c); cond(s->e, b, x);
      setBlock(x);
      return;
    }
    case SK::For: {
      size_t n = active.size();
      stmt(s->init);
      int h = newBlock(s->loc), b = newBlock(s->s1->loc), c = newBlock(s->loc), x = newBlock(s->loc);
      jump(h, s->loc);
      setBlock(h);
      if (s->e) cond(s->e, b, x); else jump(b, s->loc);
      targets.push_back({x, c, active.size()});
      setBlock(b); stmt(s->s1); jump(c, s->loc);
      targets.pop_back();
      setBlock(c);
      if (s->e2) effect(s->e2);
      jump(h, s->loc);
      setBlock(x);
      endTo(n, s->loc);
      active.resize(n);
      return;
    }
    case SK::Switch: {
      IExpr* v = value(s->e);
      SwitchCtx c;
      c.block = B;
      c.ty = v->ty;
      c.act = active;
      switches.push_back(c);
      int x = newBlock(s->loc), dead = newBlock(s->loc);
      size_t nact = active.size();
      // cont == -2 marks a switch: "continue" looks past it to the enclosing loop.
      targets.push_back({x, -2, nact});
      setBlock(dead); stmt(s->s1); jump(x, s->loc);
      targets.pop_back();
      SwitchCtx& q = switches.back();
      Block& b = F->blocks[q.block];
      b.term = TermK::Switch;
      b.cond = v;
      b.tloc = s->loc;
      for (auto& k : q.cases) { b.cases.push_back(k.first); b.succ.push_back(k.second); }
      b.succ.push_back(q.def >= 0 ? q.def : x);
      switches.pop_back();
      setBlock(x);
      return;
    }
    case SK::Case: case SK::Default: {
      SwitchCtx& q = switches.back();
      int b = newBlock(s->loc);
      jump(b, s->loc);
      int entry = b;
      if (active != q.act) {
        entry = newBlock(s->loc);
        fix(entry, q.act, active, s->loc);
        int save = B;
        setBlock(entry); jump(b, s->loc);
        setBlock(save);
      }
      if (s->k == SK::Default) {
        if (q.def >= 0) throw CompileError(s->loc, "duplicate default");
        q.def = entry;
      } else {
        // the value is compared in the promoted type of the switch
        i128 m = pow2((int)q.ty->size * 8), v = ((s->lo % m) + m) % m;
        if (q.ty->sgn && v > q.ty->maxVal()) v -= m;
        q.cases.push_back({v, entry});
      }
      setBlock(b);
      stmt(s->s1);
      return;
    }
    case SK::Break: case SK::Continue: {
      size_t k = targets.size() - 1;
      if (s->k == SK::Continue) while (targets[k].cont == -2) k--;
      endTo(targets[k].nact, s->loc);
      jump(s->k == SK::Break ? targets[k].brk : targets[k].cont, s->loc);
      setBlock(newBlock(s->loc));
      return;
    }
    case SK::Return: {
      if (s->e) {
        if (s->e->ty->k == TK::Struct) {
          IExpr* v = agg(s->e);
          Instr& i = emit(IK::Copy, s->loc);
          i.dst = addrVar(F->retVar, s->loc); i.src = v; i.ty = s->e->ty;
        } else {
          IExpr* v = value(s->e);
          store(addrVar(F->retVar, s->loc), v, v->ty, s->loc);
        }
      }
      Block& b = F->blocks[B];
      b.term = TermK::Ret;
      b.tloc = s->loc;
      setBlock(newBlock(s->loc));
      return;
    }
    case SK::Goto:
      gotos.push_back({B, s->label, active, s->loc});
      setBlock(newBlock(s->loc));
      return;
    case SK::Label: {
      if (labels.count(s->label)) throw CompileError(s->loc, "duplicate label '" + s->label + "'");
      int b = newBlock(s->loc);
      jump(b, s->loc);
      labels[s->label] = {b, active};
      setBlock(b);
      stmt(s->s1);
      return;
    }
  }
}

void Lower::function(FuncDecl* f) {
  F = &P.funcs[f->idx];
  F->blocks.clear();
  active.clear(); targets.clear(); switches.clear(); gotos.clear(); labels.clear();
  for (Var* v : f->params) F->params.push_back(v->id);
  if (f->ty->elem->k != TK::Void) {
    F->retVar = temp(f->ty->elem, f->loc);
    F->temps.pop_back();
    U.vars[F->retVar]->name = "return value";
    if (f->ty->elem->k == TK::Struct) U.vars[F->retVar]->addrTaken = true;
  }
  setBlock(newBlock(f->loc));
  stmt(f->body);
  if (f->name == "main" && F->retVar >= 0) store(addrVar(F->retVar, f->loc), konst(0, P.var(F->retVar).ty, f->loc), P.var(F->retVar).ty, f->loc);
  F->blocks[B].term = TermK::Ret;
  F->blocks[B].tloc = f->loc;
  for (auto& g : gotos) {
    auto it = labels.find(g.label);
    if (it == labels.end()) throw CompileError(g.loc, "no label '" + g.label + "'");
    fix(g.block, g.act, it->second.act, g.loc);
    setBlock(g.block);
    jump(it->second.block, g.loc);
  }
  // Drop blocks that nothing reaches: they come from code after jumps.
  std::vector<int> ren(F->blocks.size(), -1), stack{0};
  ren[0] = 0;
  while (!stack.empty()) {
    int b = stack.back();
    stack.pop_back();
    for (int s : F->blocks[b].succ) if (ren[s] < 0) { ren[s] = 0; stack.push_back(s); }
  }
  std::vector<Block> keep;
  for (size_t i = 0; i < ren.size(); i++) if (ren[i] == 0) { ren[i] = (int)keep.size(); keep.push_back(F->blocks[i]); }
  for (auto& b : keep) for (int& s : b.succ) s = ren[s];
  F->blocks = keep;
}

void Lower::globals() {
  Func g;
  g.name = "<initialisers>";
  g.idx = (int)P.funcs.size();
  g.defined = true;
  g.ty = U.types.func(U.types.Void, {}, false, false);
  P.funcs.push_back(g);
  P.initFn = g.idx;
  F = &P.funcs.back();
  setBlock(newBlock(Loc{}));
  size_t n = U.vars.size();
  for (size_t i = 0; i < n; i++) {
    Var* v = U.vars[i].get();
    if (!v->global || v->isExtern) continue;
    for (auto& it : v->init) if (side(it.e)) throw CompileError(it.e->loc, "initialiser is not constant");
    if (v->init.empty()) continue;
    initVar(v, false);
  }
  if (F->blocks.size() != 1) throw CompileError(Loc{0, 1, 1}, "a global initialiser needs control flow");
  F->blocks[B].term = TermK::Ret;
}

BI builtinOf(const std::string& n) {
  static const std::map<std::string, BI> m = {
    {"__wardstone_int", BI::WsInt}, {"__wardstone_long", BI::WsLong}, {"__wardstone_double", BI::WsDouble}, {"__wardstone_check", BI::WsCheck},
    {"__wardstone_assume", BI::WsAssume}, {"__wardstone_taint", BI::WsTaint}, {"__wardstone_sink", BI::WsSink}, {"malloc", BI::Malloc}, {"calloc", BI::Calloc},
    {"realloc", BI::Realloc}, {"free", BI::Free}, {"exit", BI::Exit}, {"abort", BI::Abort}, {"memcpy", BI::Memcpy}, {"memmove", BI::Memmove},
    {"memset", BI::Memset}, {"memcmp", BI::Memcmp}, {"strlen", BI::Strlen}, {"strcpy", BI::Strcpy}, {"strncpy", BI::Strncpy}, {"strcat", BI::Strcat},
    {"strcmp", BI::Strcmp}, {"strncmp", BI::Strncmp}, {"strchr", BI::Strchr}, {"printf", BI::Printf}, {"fprintf", BI::Fprintf}, {"snprintf", BI::Snprintf},
    {"puts", BI::Puts}, {"putchar", BI::Putchar}, {"getchar", BI::Getchar}, {"fgets", BI::Fgets}, {"abs", BI::Abs}, {"labs", BI::Labs}, {"atoi", BI::Atoi},
    {"rand", BI::Rand}, {"srand", BI::Srand}, {"getenv", BI::Getenv}, {"system", BI::System}, {"sqrt", BI::Sqrt}, {"fabs", BI::Fabs}, {"floor", BI::Floor},
    {"ceil", BI::Ceil}, {"sin", BI::Sin}, {"cos", BI::Cos}, {"exp", BI::Exp}, {"log", BI::Log}, {"sqrtf", BI::Sqrtf}, {"fabsf", BI::Fabsf},
    {"isdigit", BI::Isx}, {"isalpha", BI::Isx}, {"isspace", BI::Isx}, {"isupper", BI::Isx}, {"islower", BI::Isx}, {"isalnum", BI::Isx},
    {"toupper", BI::Tox}, {"tolower", BI::Tox}};
  auto it = m.find(n);
  return it == m.end() ? BI::Unknown : it->second;
}

Program lowerUnit(std::unique_ptr<Unit> u) {
  Program P;
  P.unit = std::move(u);
  Unit& U = *P.unit;
  for (auto& f : U.funcs) {
    Func g;
    g.name = f->name;
    g.idx = f->idx;
    g.ty = f->ty;
    g.loc = f->loc;
    g.defined = f->body != nullptr;
    if (!g.defined) g.bi = builtinOf(f->name);
    P.funcs.push_back(g);
  }
  Lower L(P);
  for (auto& f : U.funcs) if (f->body) {
    L.function(f.get());
    if (f->name == "main") P.mainFn = f->idx;
  }
  L.globals();
  // Recursive groups of the call graph (indirect calls may reach any function whose address is taken).
  size_t n = P.funcs.size();
  std::vector<std::set<int>> cg(n);
  std::set<int> taken;
  for (auto& e : P.exprs) if (e->k == XK::FuncAddr) taken.insert(e->fn);
  for (auto& f : P.funcs) for (auto& b : f.blocks) for (auto& i : b.ins) if (i.k == IK::Call) {
    if (i.fn >= 0) cg[f.idx].insert(i.fn); else cg[f.idx].insert(taken.begin(), taken.end());
  }
  std::vector<int> num(n, 0), low(n, 0), st;
  std::vector<bool> on(n, false);
  int cnt = 0, comp = 0;
  std::function<void(int)> dfs = [&](int v) {
    num[v] = low[v] = ++cnt;
    st.push_back(v);
    on[v] = true;
    for (int w : cg[v]) {
      if (!num[w]) { dfs(w); low[v] = std::min(low[v], low[w]); }
      else if (on[w]) low[v] = std::min(low[v], num[w]);
    }
    if (low[v] == num[v]) {
      int size = 0, w;
      do { w = st.back(); st.pop_back(); on[w] = false; P.funcs[w].scc = comp; size++; } while (w != v);
      if (size > 1 || cg[v].count(v)) for (auto& f : P.funcs) if (f.scc == comp) f.recursive = true;
      comp++;
    }
  };
  for (size_t i = 0; i < n; i++) if (!num[i]) dfs((int)i);
  return P;
}

std::string Program::locStr(Loc l) const {
  if (l.file < 0 || l.file >= (int)unit->files.size()) return "?";
  return unit->files[l.file] + ":" + std::to_string(l.line) + ":" + std::to_string(l.col);
}

std::string dumpExpr(const Program& p, const IExpr* e) {
  if (!e) return "";
  switch (e->k) {
    case XK::Const: return e->ty->isPtr() ? (e->iv == 0 ? "NULL" : "(ptr)" + str128(e->iv)) : str128(e->iv);
    case XK::FConst: return fmtDouble(e->fv);
    case XK::AddrVar: return "&" + p.var(e->var).name + (e->iv ? "+" + str128(e->iv) : "");
    case XK::FuncAddr: return "&" + p.funcs[e->fn].name;
    case XK::Load:
      if (e->a->k == XK::AddrVar && e->a->iv == 0 && p.var(e->a->var).ty->isScalar()) return p.var(e->a->var).name;
      return "*(" + dumpExpr(p, e->a) + ")" + (e->bfOff >= 0 ? "{" + std::to_string(e->bfOff) + ":" + std::to_string(e->bfW) + "}" : "");
    case XK::Un: return std::string(opText(e->op)) + dumpExpr(p, e->a);
    case XK::Bin: return "(" + dumpExpr(p, e->a) + " " + opText(e->op) + " " + dumpExpr(p, e->b) + ")";
    case XK::Cast: return "(" + typeName(e->ty) + ")" + dumpExpr(p, e->a);
    case XK::PtrAdd: {
      std::string s = "(" + dumpExpr(p, e->a);
      if (e->b) s += " + " + dumpExpr(p, e->b) + "*" + std::to_string(e->scale);
      if (e->iv) s += " + " + str128(e->iv);
      return s + ")";
    }
  }
  return "?";
}

std::string dumpCfg(const Program& p, bool dot) {
  std::string o = dot ? "digraph cfg {\n  node [shape=box,fontname=monospace];\n" : "";
  for (auto& f : p.funcs) {
    if (!f.defined) continue;
    if (!dot) o += "function " + f.name + (f.recursive ? " (recursive)" : "") + "\n";
    for (size_t b = 0; b < f.blocks.size(); b++) {
      const Block& B = f.blocks[b];
      std::vector<std::string> ls;
      for (auto& i : B.ins) {
        std::string s;
        switch (i.k) {
          case IK::Store: s = "*(" + dumpExpr(p, i.dst) + ") := " + dumpExpr(p, i.src); break;
          case IK::Copy: s = "copy " + dumpExpr(p, i.dst) + " <- " + dumpExpr(p, i.src) + " (" + std::to_string(i.ty->size) + " bytes)"; break;
          case IK::Call:
            s = (i.var >= 0 ? p.var(i.var).name + " := " : "") + (i.fn >= 0 ? p.funcs[i.fn].name : "(*" + dumpExpr(p, i.fnp) + ")") + "(";
            for (size_t k = 0; k < i.args.size(); k++) s += (k ? ", " : "") + dumpExpr(p, i.args[k]);
            s += ")";
            break;
          case IK::Begin: s = "begin " + p.var(i.var).name; break;
          case IK::End: s = "end " + p.var(i.var).name; break;
          case IK::Zero: s = "zero " + p.var(i.var).name; break;
          case IK::Check: s = "assert " + dumpExpr(p, i.src); break;
          case IK::Assume: s = "assume " + dumpExpr(p, i.src); break;
          case IK::Point: s = "eval " + dumpExpr(p, i.src); break;
        }
        ls.push_back(s);
      }
      std::string t;
      if (B.term == TermK::Jump) t = "jump b" + std::to_string(B.succ[0]);
      else if (B.term == TermK::Br) t = "if " + dumpExpr(p, B.cond) + " then b" + std::to_string(B.succ[0]) + " else b" + std::to_string(B.succ[1]);
      else if (B.term == TermK::Switch) t = "switch " + dumpExpr(p, B.cond);
      else if (B.term == TermK::Ret) t = "return";
      else t = "stop";
      ls.push_back(t);
      if (dot) {
        std::string id = "f" + std::to_string(f.idx) + "b" + std::to_string(b);
        o += "  " + id + " [label=\"" + (b == 0 ? f.name + "\\l" : "");
        for (auto& l : ls) for (char c : l + "\x01") { if (c == '\x01') o += "\\l"; else { if (c == '"' || c == '\\') o += '\\'; o += c; } }
        o += "\"];\n";
        for (size_t k = 0; k < B.succ.size(); k++)
          o += "  " + id + " -> f" + std::to_string(f.idx) + "b" + std::to_string(B.succ[k]) +
               (B.term == TermK::Br ? (k ? " [label=no]" : " [label=yes]") : B.term == TermK::Switch ? " [label=\"" + (k < B.cases.size() ? str128(B.cases[k]) : "default") + "\"]" : "") + ";\n";
      } else {
        o += "  b" + std::to_string(b) + ":  ; line " + std::to_string(B.loc.line) + "\n";
        for (auto& l : ls) o += "    " + l + "\n";
      }
    }
  }
  return dot ? o + "}\n" : o;
}

}  // namespace ws
