#include "lower.hpp"

namespace ws {

IExpr* Lower::mk(XK k, Type* ty, Loc l) {
  P.exprs.push_back(std::make_unique<IExpr>());
  IExpr* e = P.exprs.back().get();
  e->k = k; e->ty = ty; e->loc = l;
  e->id = P.nextId++;
  return e;
}
IExpr* Lower::konst(i128 v, Type* ty, Loc l) {
  IExpr* e = mk(XK::Const, ty, l);
  e->iv = v;
  return e;
}
IExpr* Lower::addrVar(int v, Loc l) {
  IExpr* e = mk(XK::AddrVar, U.types.ptr(P.var(v).ty), l);
  e->var = v;
  return e;
}
IExpr* Lower::load(IExpr* addr, Type* ty, Loc l, int bfOff, int bfW) {
  IExpr* e = mk(XK::Load, ty, l);
  e->a = addr;
  e->bfOff = bfOff;
  e->bfW = bfW;
  return e;
}
IExpr* Lower::bin(Op op, IExpr* a, IExpr* b, Type* ty, Loc l) {
  IExpr* e = mk(XK::Bin, ty, l);
  e->op = op; e->a = a; e->b = b;
  return e;
}
IExpr* Lower::castI(IExpr* a, Type* ty, Loc l) {
  if (a->ty == ty) return a;
  IExpr* e = mk(XK::Cast, ty, l);
  e->a = a;
  return e;
}
IExpr* Lower::loadVar(int v, Loc l) { return load(addrVar(v, l), P.var(v).ty, l); }
int Lower::temp(Type* ty, Loc l) {
  U.vars.push_back(std::make_unique<Var>());
  Var* v = U.vars.back().get();
  v->id = (int)U.vars.size() - 1;
  v->name = "t" + std::to_string(v->id);
  v->ty = ty;
  v->temp = true;
  v->loc = l;
  v->owner = F->idx;
  F->temps.push_back(v->id);
  return v->id;
}
Instr& Lower::emit(IK k, Loc l) {
  auto& ins = F->blocks[B].ins;
  ins.emplace_back();
  ins.back().k = k;
  ins.back().loc = l;
  ins.back().id = P.nextId++;
  return ins.back();
}
void Lower::store(IExpr* addr, IExpr* v, Type* ty, Loc l, int bfOff, int bfW) {
  Instr& i = emit(IK::Store, l);
  i.dst = addr; i.src = v; i.ty = ty; i.bfOff = bfOff; i.bfW = bfW;
}
IExpr* Lower::spill(IExpr* e, Loc l) {
  if (e->k == XK::Const || e->k == XK::FConst || e->k == XK::AddrVar || e->k == XK::FuncAddr) return e;
  if (e->k == XK::Load && e->a->k == XK::AddrVar && P.var(e->a->var).temp) return e;
  int t = temp(e->ty, l);
  store(addrVar(t, l), e, e->ty, l);
  return loadVar(t, l);
}
int Lower::newBlock(Loc l) {
  F->blocks.emplace_back();
  F->blocks.back().loc = l;
  return (int)F->blocks.size() - 1;
}
void Lower::jump(int to, Loc l) {
  Block& b = F->blocks[B];
  b.term = TermK::Jump;
  b.succ = {to};
  b.tloc = l;
}
void Lower::br(IExpr* c, int t, int f, Loc l) {
  Block& b = F->blocks[B];
  b.term = TermK::Br;
  b.cond = c;
  b.succ = {t, f};
  b.tloc = l;
}

bool Lower::side(Expr* e) {
  if (!e) return false;
  if (e->k == EK::Assign || e->k == EK::OpAssign || e->k == EK::IncDec || e->k == EK::Call || e->k == EK::CompoundLit) return true;
  return side(e->a) || side(e->b) || side(e->c);
}

IExpr* Lower::ptrAdd(Expr* base, Expr* idx, bool neg, bool strict, Type* ty, Loc l) {
  IExpr* a = value(base);
  if (side(idx)) a = spill(a, l);
  IExpr* i = value(idx);
  if (neg) {
    IExpr* z = mk(XK::Un, i->ty, l);
    z->op = Op::Neg;
    z->a = i;
    i = z;
  }
  IExpr* e = mk(XK::PtrAdd, ty, l);
  e->a = a;
  e->b = i;
  e->scale = ty->elem->size;
  if (base->k == EK::Decay) { e->count = base->a->ty->count; e->strict = strict; }
  return e;
}

Lower::LV Lower::lval(Expr* e, bool access) {
  switch (e->k) {
    case EK::Var: return {addrVar(e->var->id, e->loc)};
    case EK::CompoundLit:
      F->temps.push_back(e->var->id);
      e->var->owner = F->idx;
      initVar(e->var, false);
      return {addrVar(e->var->id, e->loc)};
    case EK::Deref: {
      Expr* q = e->a;
      if (q->k == EK::Bin && q->op == Op::Add && q->ty->isPtr()) return {ptrAdd(q->a, q->b, false, access, q->ty, q->loc)};
      return {value(q)};
    }
    case EK::Member: {
      IExpr* b = e->a->lv ? lval(e->a, true).addr : agg(e->a);
      IExpr* r;
      Type* pt = U.types.ptr(e->ty);
      if (b->k == XK::AddrVar) {
        r = mk(XK::AddrVar, pt, e->loc);
        r->var = b->var;
        r->iv = b->iv + e->fld.off;
      } else if (b->k == XK::Const) {
        r = konst(b->iv + e->fld.off, pt, e->loc);
      } else if (b->k == XK::PtrAdd && !(b->a->k == XK::Const)) {
        r = mk(XK::PtrAdd, pt, e->loc);
        *r = *b;
        r->id = P.nextId++;
        r->ty = pt;
        r->iv += e->fld.off;
        r->loc = e->loc;
      } else {
        r = mk(XK::PtrAdd, pt, e->loc);
        r->a = b;
        r->iv = e->fld.off;
      }
      return {r, e->fld.bfOff, e->fld.bfW};
    }
    case EK::Decay: return lval(e->a, access);
    default: throw CompileError(e->loc, "expression is not an lvalue");
  }
}

IExpr* Lower::agg(Expr* e) {
  switch (e->k) {
    case EK::Var: case EK::Deref: case EK::CompoundLit: return lval(e, true).addr;
    case EK::Member: return lval(e, true).addr;
    case EK::Call: return call(e, true);
    case EK::Assign: {
      IExpr* s = agg(e->b);
      if (side(e->a)) s = spill(s, e->loc);
      IExpr* d = lval(e->a, true).addr;
      Instr& i = emit(IK::Copy, e->loc);
      i.dst = d; i.src = s; i.ty = e->ty;
      return d;
    }
    case EK::Comma: effect(e->a); return agg(e->b);
    case EK::Cond: {
      int t = temp(e->ty, e->loc);
      U.vars[t]->addrTaken = true;
      int bt = newBlock(e->b->loc), bf = newBlock(e->c->loc), bj = newBlock(e->loc);
      cond(e->a, bt, bf);
      for (int k = 0; k < 2; k++) {
        setBlock(k ? bf : bt);
        IExpr* s = agg(k ? e->c : e->b);
        Instr& i = emit(IK::Copy, e->loc);
        i.dst = addrVar(t, e->loc); i.src = s; i.ty = e->ty;
        jump(bj, e->loc);
      }
      setBlock(bj);
      return addrVar(t, e->loc);
    }
    default: throw CompileError(e->loc, "unsupported structure expression");
  }
}

IExpr* Lower::call(Expr* e, bool want) {
  IExpr* fnp = nullptr;
  if (e->fn < 0) {
    fnp = value(e->a);
    for (Expr* x : e->args) if (side(x)) { fnp = spill(fnp, e->loc); break; }
  }
  std::vector<IExpr*> args;
  for (size_t i = 0; i < e->args.size(); i++) {
    Expr* x = e->args[i];
    bool later = false;
    for (size_t k = i + 1; k < e->args.size(); k++) later |= side(e->args[k]);
    IExpr* v = x->ty->k == TK::Struct ? agg(x) : value(x);
    if (later && x->ty->k == TK::Struct) {
      int t = temp(x->ty, x->loc);
      U.vars[t]->addrTaken = true;
      Instr& c = emit(IK::Copy, x->loc);
      c.dst = addrVar(t, x->loc); c.src = v; c.ty = x->ty;
      v = addrVar(t, x->loc);
    } else if (later) v = spill(v, x->loc);
    args.push_back(v);
  }
  int ret = -1;
  if (e->ty->k != TK::Void && (want || e->ty->k == TK::Struct)) {
    ret = temp(e->ty, e->loc);
    if (e->ty->k == TK::Struct) U.vars[ret]->addrTaken = true;
  }
  Instr& i = emit(IK::Call, e->loc);
  i.fn = e->fn;
  i.fnp = fnp;
  i.args = args;
  i.var = ret;
  i.ty = e->ty;
  if (ret < 0) return nullptr;
  return e->ty->k == TK::Struct ? addrVar(ret, e->loc) : loadVar(ret, e->loc);
}

void Lower::effect(Expr* e) {
  if (e->ty->k == TK::Struct) { agg(e); return; }
  if (e->ty->k == TK::Array) { lval(e, false); return; }
  if (e->ty->k == TK::Func) { if (e->k == EK::Deref) effect(e->a); return; }
  IExpr* v = value(e, false);
  // An unused value is still evaluated, so that its errors are seen.
  if (v && v->k != XK::Const && v->k != XK::FConst && v->k != XK::AddrVar && v->k != XK::FuncAddr) {
    Instr& i = emit(IK::Point, e->loc);
    i.src = v;
  }
}

void Lower::cond(Expr* e, int t, int f) {
  if (e->k == EK::LNot) { cond(e->a, f, t); return; }
  if (e->k == EK::LAnd || e->k == EK::LOr) {
    int m = newBlock(e->b->loc);
    if (e->k == EK::LAnd) cond(e->a, m, f); else cond(e->a, t, m);
    setBlock(m);
    cond(e->b, t, f);
    return;
  }
  if (e->k == EK::Comma) { effect(e->a); cond(e->b, t, f); return; }
  br(value(e), t, f, e->loc);
}

IExpr* Lower::value(Expr* e, bool want) {
  switch (e->k) {
    case EK::Int: return konst(e->iv, e->ty, e->loc);
    case EK::Float: { IExpr* r = mk(XK::FConst, e->ty, e->loc); r->fv = e->fv; return r; }
    case EK::Var: case EK::Deref: case EK::Member: {
      LV l = lval(e, true);
      return load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
    }
    case EK::CompoundLit: return load(lval(e, true).addr, e->ty, e->loc);
    case EK::Func: { IExpr* r = mk(XK::FuncAddr, U.types.ptr(e->ty), e->loc); r->fn = e->fn; return r; }
    case EK::Decay: {
      LV l = lval(e->a, true);
      IExpr* r = mk(l.addr->k, e->ty, e->loc);
      int id = r->id;
      *r = *l.addr;
      r->id = id;
      r->ty = e->ty;
      return r;
    }
    case EK::Addr: {
      if (e->a->ty->k == TK::Func) return e->a->k == EK::Func ? value(e->a) : value(e->a->a);
      if (e->a->ty->k == TK::Struct && !e->a->lv) throw CompileError(e->loc, "address of a temporary structure");
      LV l = lval(e->a, false);
      if (l.addr->ty == e->ty) return l.addr;
      IExpr* r = mk(l.addr->k, e->ty, e->loc);
      int id = r->id;
      *r = *l.addr;
      r->id = id;
      r->ty = e->ty;
      return r;
    }
    case EK::Neg: case EK::BitNot: case EK::LNot: {
      if (e->k == EK::LNot && (e->a->k == EK::LAnd || e->a->k == EK::LOr)) break;
      IExpr* a = value(e->a);
      if (e->k == EK::LNot) {
        IExpr* z = a->ty->k == TK::Float ? mk(XK::FConst, a->ty, e->loc) : konst(0, a->ty, e->loc);
        return bin(Op::Eq, a, z, e->ty, e->loc);
      }
      IExpr* r = mk(XK::Un, e->ty, e->loc);
      r->op = e->k == EK::Neg ? Op::Neg : Op::BitNot;
      r->a = a;
      return r;
    }
    case EK::Bin: {
      if (e->ty->isPtr()) return ptrAdd(e->a, e->b, e->op == Op::Sub, false, e->ty, e->loc);
      IExpr* a = value(e->a);
      if (side(e->b)) a = spill(a, e->loc);
      IExpr* b = value(e->b);
      IExpr* r = bin(e->op, a, b, e->ty, e->loc);
      if (e->a->ty->isPtr() && e->op == Op::Sub) r->scale = e->a->ty->elem->size;
      return r;
    }
    case EK::Cast: {
      if (e->ty->k == TK::Void) { effect(e->a); return nullptr; }
      IExpr* a = value(e->a);
      IExpr* r = castI(a, e->ty, e->loc);
      return r;
    }
    case EK::Comma:
      effect(e->a);
      return value(e->b, want);
    case EK::Assign: {
      if (e->ty->k == TK::Struct) { agg(e); return nullptr; }
      LV l{};
      bool lfirst = side(e->a);
      if (lfirst) { l = lval(e->a, true); if (side(e->b)) l.addr = spill(l.addr, e->loc); }
      IExpr* v = value(e->b);
      if (want) v = spill(v, e->loc);
      if (!lfirst) l = lval(e->a, true);
      store(l.addr, v, e->ty, e->loc, l.bfOff, l.bfW);
      if (want && l.bfOff >= 0) return load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
      return want ? v : nullptr;
    }
    case EK::OpAssign: {
      LV l = lval(e->a, true);
      if (side(e->b) && l.addr->k != XK::AddrVar) l.addr = spill(l.addr, e->loc);
      IExpr* r = value(e->b);
      IExpr* old = load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
      IExpr* v;
      if (e->ty->isPtr()) {
        if (e->op == Op::Sub) { IExpr* z = mk(XK::Un, r->ty, e->loc); z->op = Op::Neg; z->a = r; r = z; }
        v = mk(XK::PtrAdd, e->ty, e->loc);
        v->a = old; v->b = r; v->scale = e->ty->elem->size;
      } else v = castI(bin(e->op, castI(old, e->opTy, e->loc), r, e->opTy, e->loc), e->ty, e->loc);
      if (want) v = spill(v, e->loc);
      store(l.addr, v, e->ty, e->loc, l.bfOff, l.bfW);
      if (want && l.bfOff >= 0) return load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
      return want ? v : nullptr;
    }
    case EK::IncDec: {
      LV l = lval(e->a, true);
      IExpr* old = load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
      if (want && e->post) {
        old = spill(old, e->loc);
      }
      IExpr* v;
      if (e->ty->isPtr()) {
        v = mk(XK::PtrAdd, e->ty, e->loc);
        v->a = old;
        v->b = konst(e->op == Op::Add ? 1 : -1, U.types.Long, e->loc);
        v->scale = e->ty->elem->size;
      } else {
        Type* ct = e->ty->isInt() && (e->ty->size < 4 || e->ty->k == TK::Bool || (l.bfOff >= 0 && l.bfW < 32)) ? U.types.Int : e->ty;
        IExpr* one;
        if (ct->k == TK::Float) { one = mk(XK::FConst, ct, e->loc); one->fv = 1; } else one = konst(1, ct, e->loc);
        v = castI(bin(e->op, castI(old, ct, e->loc), one, ct, e->loc), e->ty, e->loc);
      }
      if (want && !e->post) v = spill(v, e->loc);
      store(l.addr, v, e->ty, e->loc, l.bfOff, l.bfW);
      if (want && !e->post && l.bfOff >= 0) return load(l.addr, e->ty, e->loc, l.bfOff, l.bfW);
      return want ? (e->post ? old : v) : nullptr;
    }
    case EK::Call: return call(e, want);
    case EK::Cond: {
      if (e->ty->k == TK::Void || !want) {
        int bt = newBlock(e->b->loc), bf = newBlock(e->c->loc), bj = newBlock(e->loc);
        cond(e->a, bt, bf);
        setBlock(bt); effect(e->b); jump(bj, e->loc);
        setBlock(bf); effect(e->c); jump(bj, e->loc);
        setBlock(bj);
        return nullptr;
      }
      [[fallthrough]];
    }
    case EK::LAnd: case EK::LOr: break;
    default: throw CompileError(e->loc, "unsupported expression");
  }
  // ?:, && and || (and their negation) in a value context
  int t = temp(e->ty, e->loc);
  bool c = e->k == EK::Cond;
  int bt = newBlock(c ? e->b->loc : e->loc), bf = newBlock(c ? e->c->loc : e->loc), bj = newBlock(e->loc);
  cond(c ? e->a : e, bt, bf);
  setBlock(bt);
  store(addrVar(t, e->loc), c ? value(e->b) : konst(1, e->ty, e->loc), e->ty, e->loc);
  jump(bj, e->loc);
  setBlock(bf);
  store(addrVar(t, e->loc), c ? value(e->c) : konst(0, e->ty, e->loc), e->ty, e->loc);
  jump(bj, e->loc);
  setBlock(bj);
  return loadVar(t, e->loc);
}

}  // namespace ws
