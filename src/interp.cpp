#include "interp.hpp"

#include <cmath>
#include <cstring>

namespace ws {

namespace {
bool truth(const CVal& v) { return v.isF ? v.f != 0 : v.i != 0; }
}  // namespace

i128 wrapInt(i128 v, const Type* ty) {
  if (ty->k == TK::Bool) return v != 0;
  if (ty->size == 8) return ty->sgn ? (i128)(i64)(u64)v : (i128)(u64)v;
  i128 m = pow2((int)ty->size * 8);
  v = ((v % m) + m) % m;
  if (ty->sgn && v > ty->maxVal()) v -= m;
  return v;
}

void Interp::error(AK k, Loc l, const std::string& d) {
  err = {k, l, d};
  throw Halt{RunEnd::Error};
}

int Interp::alloc(i64 size, int var) {
  CObj o;
  o.size = size;
  o.bytes.assign((size_t)size, 0xA5);
  o.init.assign((size_t)size, 0);
  o.var = var;
  objs.push_back(std::move(o));
  return (int)objs.size() - 1;
}

i128 Interp::input(i128 lo, i128 hi, Loc l) {
  i128 v = lo;
  if (nextInput < inputs.size()) {
    v = inputs[nextInput];
    if (v < lo || v > hi) {
      i128 n = hi - lo + 1;
      v = lo + (((v - lo) % n) + n) % n;
    }
  }
  nextInput++;
  used.push_back({l, lo, hi, v});
  return v;
}

std::pair<int, i64> Interp::access(u64 p, i64 size, int align, Loc l, bool write) {
  if (p == 0) error(AK::NullDeref, l);
  int o = pobj(p);
  i64 off = poff(p);
  if (o < 0 || o >= (int)objs.size()) error(AK::InvalidPtr, l);
  CObj& c = objs[o];
  if (c.fn >= 0) error(AK::InvalidPtr, l);
  if (!c.alive) error(AK::Dangling, l);
  if (off < 0 || off + size > c.size) error(AK::OutOfBounds, l, "offset " + std::to_string(off) + ", access of " + std::to_string(size) + " bytes, object of " + std::to_string(c.size));
  if (align > 1 && off % align) error(AK::Misaligned, l);
  if (write && c.readOnly) error(AK::ReadOnlyWrite, l);
  return {o, off};
}

bool Interp::readScalar(int obj, i64 off, Type* ty, int bfOff, int bfW, CVal& out) const {
  const CObj& c = objs[obj];
  if (off < 0 || off + ty->size > c.size) return false;
  u64 raw = 0;
  if (bfOff >= 0) {
    u64 ini = 0;
    for (int k = 0; k < (int)ty->size; k++) {
      raw |= (u64)c.bytes[off + k] << (8 * k);
      // the bits of a bit-field are tracked one by one in the shadow byte
      ini |= (u64)c.init[off + k] << (8 * k);
    }
    u64 m = bfW == 64 ? ~0ull : ((1ull << bfW) - 1);
    if (((ini >> bfOff) & m) != m) return false;
    u64 v = (raw >> bfOff) & m;
    out.i = ty->sgn && bfW < 64 && (v >> (bfW - 1) & 1) ? (i128)v - ((i128)1 << bfW) : ty->sgn ? (i128)(i64)v : (i128)v;
    out.isF = false;
    return true;
  }
  for (int k = 0; k < (int)ty->size; k++) {
    if (c.init[off + k] != 0xFF) return false;
    raw |= (u64)c.bytes[off + k] << (8 * k);
  }
  if (ty->k == TK::Float) {
    out.isF = true;
    if (ty->size == 4) { float f; uint32_t r = (uint32_t)raw; memcpy(&f, &r, 4); out.f = f; }
    else memcpy(&out.f, &raw, 8);
  } else {
    out.isF = false;
    out.i = ty->isPtr() ? (i128)raw : ty->k == TK::Bool ? (i128)(raw & 0xff) : wrapInt((i128)raw, ty);
  }
  return true;
}

CVal Interp::loadAt(u64 p, Type* ty, int bfOff, int bfW, Loc l) {
  auto [o, off] = access(p, ty->size, ty->align, l, false);
  CVal v;
  if (!readScalar(o, off, ty, bfOff, bfW, v)) error(AK::Uninit, l);
  return v;
}

void Interp::storeAt(u64 p, Type* ty, int bfOff, int bfW, const CVal& v, Loc l) {
  auto [o, off] = access(p, ty->size, ty->align, l, true);
  CObj& c = objs[o];
  u64 raw;
  if (ty->k == TK::Float) {
    if (ty->size == 4) { float f = (float)v.f; uint32_t r; memcpy(&r, &f, 4); raw = r; }
    else memcpy(&raw, &v.f, 8);
  } else raw = (u64)v.i;
  if (bfOff >= 0) {
    u64 m = (bfW == 64 ? ~0ull : ((1ull << bfW) - 1)) << bfOff;
    u64 val = (ty->k == TK::Bool ? (u64)(v.i != 0) : raw) << bfOff;
    for (int k = 0; k < (int)ty->size; k++) {
      uint8_t mb = (uint8_t)(m >> (8 * k));
      c.bytes[off + k] = (uint8_t)((c.bytes[off + k] & ~mb) | ((uint8_t)(val >> (8 * k)) & mb));
      c.init[off + k] |= mb;
    }
    return;
  }
  for (int k = 0; k < (int)ty->size; k++) { c.bytes[off + k] = (uint8_t)(raw >> (8 * k)); c.init[off + k] = 0xFF; }
}

CVal Interp::convert(const CVal& v, Type* from, Type* to, Loc l) {
  CVal r;
  if (to->k == TK::Float) {
    r.isF = true;
    if (v.isF) {
      r.f = to->size == 4 ? (double)(float)v.f : v.f;
      if (std::isinf(r.f) && !std::isinf(v.f)) error(AK::FloatOverflow, l);
    } else r.f = to->size == 4 ? (double)(from->sgn || from->size < 8 ? (float)(i64)v.i : (float)(u64)v.i) : (from->sgn || from->size < 8 ? (double)(i64)v.i : (double)(u64)v.i);
    return r;
  }
  if (to->k == TK::Bool) { r.i = truth(v); return r; }
  if (v.isF) {
    double t = std::trunc(v.f);
    if (!(t >= (double)to->minVal() && t <= (double)to->maxVal()) || (i128)t < to->minVal() || (i128)t > to->maxVal()) error(AK::FloatCast, l);
    r.i = (i128)t;
    return r;
  }
  if (to->isPtr()) { r.i = (i128)(u64)v.i; return r; }
  r.i = wrapInt(v.i, to);
  return r;
}

CVal Interp::eval(const IExpr* e) {
  CVal r;
  switch (e->k) {
    case XK::Const: r.i = e->iv; return r;
    case XK::FConst: r.isF = true; r.f = e->fv; return r;
    case XK::AddrVar: r.i = enc(varObj[e->var], (i64)e->iv); return r;
    case XK::FuncAddr: r.i = enc(e->fn, 0); return r;
    case XK::Load: {
      CVal a = eval(e->a);
      return loadAt((u64)a.i, e->ty, e->bfOff, e->bfW, e->loc);
    }
    case XK::Cast: return convert(eval(e->a), e->a->ty, e->ty, e->loc);
    case XK::Un: {
      CVal a = eval(e->a);
      if (a.isF) { r.isF = true; r.f = -a.f; return r; }
      if (e->op == Op::BitNot) { r.i = wrapInt(~a.i, e->ty); return r; }
      r.i = -a.i;
      if (e->ty->sgn) { if (r.i > e->ty->maxVal()) error(AK::Overflow, e->loc); }
      else r.i = wrapInt(r.i, e->ty);
      return r;
    }
    case XK::PtrAdd: {
      CVal a = eval(e->a);
      i128 d = e->iv;
      if (e->b) {
        CVal b = eval(e->b);
        if (e->count >= 0 && (b.i < 0 || b.i > e->count || (e->strict && b.i == e->count))) error(AK::OutOfBounds, e->loc, "index " + str128(b.i) + " of " + std::to_string(e->count));
        d += b.i * e->scale;
      }
      if (d == 0) return a;
      u64 p = (u64)a.i;
      if (p == 0) error(AK::NullDeref, e->loc, "arithmetic on a null pointer");
      i128 o = (i128)poff(p) + d;
      if (o < -(1 << 30) || o > (1 << 30)) error(AK::OutOfBounds, e->loc, "pointer arithmetic leaves every object");
      if (pobj(p) < 0 || pobj(p) >= (int)objs.size()) error(AK::InvalidPtr, e->loc);
      r.i = enc(pobj(p), (i64)o);
      return r;
    }
    case XK::Bin: break;
  }
  CVal a = eval(e->a), b = eval(e->b);
  Type* ty = e->a->ty;
  if (ty->isPtr()) {
    u64 p = (u64)a.i, q = (u64)b.i;
    bool eq = e->op == Op::Eq || e->op == Op::Ne;
    if (!eq && pobj(p) != pobj(q)) error(AK::PtrCompare, e->loc);
    i64 x = poff(p), y = poff(q);
    switch (e->op) {
      case Op::Eq: r.i = p == q; break;
      case Op::Ne: r.i = p != q; break;
      case Op::Lt: r.i = x < y; break;
      case Op::Le: r.i = x <= y; break;
      case Op::Gt: r.i = x > y; break;
      case Op::Ge: r.i = x >= y; break;
      default: r.i = (x - y) / e->scale; break;
    }
    return r;
  }
  if (ty->k == TK::Float) {
    double x = a.f, y = b.f, z = 0;
    bool arith = true;
    switch (e->op) {
      case Op::Add: z = x + y; break;
      case Op::Sub: z = x - y; break;
      case Op::Mul: z = x * y; break;
      case Op::Div: z = x / y; break;
      default: arith = false;
    }
    if (arith) {
      if (ty->size == 4) z = (double)(float)z;
      if (std::isnan(z) && !std::isnan(x) && !std::isnan(y)) error(AK::FloatNan, e->loc);
      if (std::isinf(z) && !std::isinf(x) && !std::isinf(y)) error(y == 0 && e->op == Op::Div ? AK::DivZero : AK::FloatOverflow, e->loc);
      r.isF = true;
      r.f = z;
      return r;
    }
    switch (e->op) {
      case Op::Lt: r.i = x < y; break;
      case Op::Le: r.i = x <= y; break;
      case Op::Gt: r.i = x > y; break;
      case Op::Ge: r.i = x >= y; break;
      case Op::Eq: r.i = x == y; break;
      default: r.i = x != y; break;
    }
    return r;
  }
  i128 x = a.i, y = b.i, z = 0;
  switch (e->op) {
    case Op::Add: z = x + y; break;
    case Op::Sub: z = x - y; break;
    case Op::Mul: z = ty->sgn ? x * y : (i128)(u64)((u64)x * (u64)y); break;
    case Op::Div: case Op::Mod:
      if (y == 0) error(AK::DivZero, e->loc);
      if (ty->sgn && y == -1 && x == ty->minVal()) error(AK::Overflow, e->loc);
      z = e->op == Op::Div ? x / y : x % y;
      break;
    case Op::Shl:
      if (y < 0 || y >= e->ty->size * 8) error(AK::Shift, e->loc);
      if (e->ty->sgn) {
        if (x < 0 || (x << (int)y) > e->ty->maxVal()) error(AK::Shift, e->loc);
        z = x << (int)y;
      } else z = (i128)(u64)((u64)x << (int)y);
      break;
    case Op::Shr:
      if (y < 0 || y >= e->ty->size * 8) error(AK::Shift, e->loc);
      z = x >> (int)y;
      break;
    case Op::And: z = x & y; break;
    case Op::Or: z = x | y; break;
    case Op::Xor: z = x ^ y; break;
    case Op::Lt: r.i = x < y; return r;
    case Op::Le: r.i = x <= y; return r;
    case Op::Gt: r.i = x > y; return r;
    case Op::Ge: r.i = x >= y; return r;
    case Op::Eq: r.i = x == y; seenConst[x]++; seenConst[y]++; return r;
    case Op::Ne: r.i = x != y; seenConst[x]++; seenConst[y]++; return r;
    default: break;
  }
  if (e->ty->sgn) {
    if (z < e->ty->minVal() || z > e->ty->maxVal()) error(AK::Overflow, e->loc);
    r.i = z;
  } else r.i = wrapInt(z, e->ty);
  return r;
}

void Interp::exec(const Instr& i) {
  switch (i.k) {
    case IK::Store: {
      CVal v = eval(i.src);
      CVal d = eval(i.dst);
      storeAt((u64)d.i, i.ty, i.bfOff, i.bfW, v, i.loc);
      return;
    }
    case IK::Copy: {
      CVal s = eval(i.src), d = eval(i.dst);
      auto [so, sf] = access((u64)s.i, i.ty->size, i.ty->align, i.loc, false);
      auto [dob, df] = access((u64)d.i, i.ty->size, i.ty->align, i.loc, true);
      memmove(&objs[dob].bytes[df], &objs[so].bytes[sf], (size_t)i.ty->size);
      memmove(&objs[dob].init[df], &objs[so].init[sf], (size_t)i.ty->size);
      return;
    }
    case IK::Begin: {
      if (objs.size() > 400000) throw Halt{RunEnd::StepLimit};
      int old = varObj[i.var];
      if (old >= 0 && objs[old].alive) { objs[old].alive = false; objs[old].bytes.clear(); objs[old].init.clear(); }
      varObj[i.var] = alloc(P.var(i.var).ty->size, i.var);
      return;
    }
    case IK::End: {
      int o = varObj[i.var];
      if (o >= 0) { objs[o].alive = false; objs[o].bytes.clear(); objs[o].init.clear(); }
      return;
    }
    case IK::Zero: {
      CObj& o = objs[varObj[i.var]];
      std::fill(o.bytes.begin(), o.bytes.end(), 0);
      std::fill(o.init.begin(), o.init.end(), 0xFF);
      return;
    }
    case IK::Check: if (!truth(eval(i.src))) error(AK::Assertion, i.loc); return;
    case IK::Assume: if (!truth(eval(i.src))) throw Halt{RunEnd::AssumeFailed}; return;
    case IK::Point: eval(i.src); return;
    case IK::Call: {
      int f = i.fn;
      if (f < 0) {
        CVal p = eval(i.fnp);
        if (p.i == 0) error(AK::NullDeref, i.loc, "call through a null pointer");
        int o = pobj((u64)p.i);
        if (o < 0 || o >= (int)objs.size() || objs[o].fn < 0 || poff((u64)p.i) != 0) error(AK::BadCall, i.loc);
        f = objs[o].fn;
        if (!sameType(P.funcs[f].ty, i.fnp->ty->elem)) error(AK::BadCall, i.loc, "function type differs");
      }
      std::vector<CVal> a;
      for (auto* x : i.args) a.push_back(eval(x));
      const Func& F = P.funcs[f];
      if (!F.defined) {
        CVal r = builtin(F, i, a);
        if (i.var >= 0) storeAt(enc(varObj[i.var], 0), P.var(i.var).ty, -1, 0, r, i.loc);
        return;
      }
      // Structure arguments arrive as addresses.
      int ro = function(f, a, i.loc);
      if (i.var >= 0) {
        CObj &d = objs[varObj[i.var]], &s = objs[ro];
        if (!P.var(i.var).ty->isAgg()) {
          for (auto b : s.init) if (b != 0xFF) error(AK::MissingReturn, i.loc);
        }
        d.bytes = s.bytes;
        d.init = s.init;
      }
      return;
    }
  }
}

int Interp::function(int f, const std::vector<CVal>& args, Loc l) {
  const Func& F = P.funcs[f];
  if (++depth > 400) throw Halt{RunEnd::StepLimit};
  if (args.size() != F.params.size()) error(AK::BadCall, l, "wrong number of arguments");
  std::vector<std::pair<int, int>> save;
  auto fresh = [&](int v) {
    save.push_back({v, varObj[v]});
    varObj[v] = alloc(P.var(v).ty->size, v);
  };
  std::vector<int> po;
  for (size_t k = 0; k < args.size(); k++) {
    int v = F.params[k];
    Type* ty = P.var(v).ty;
    int o = alloc(ty->size, v);
    po.push_back(o);
    if (ty->k == TK::Struct) {
      auto [so, sf] = access((u64)args[k].i, ty->size, ty->align, l, false);
      memcpy(objs[o].bytes.data(), &objs[so].bytes[sf], (size_t)ty->size);
      memcpy(objs[o].init.data(), &objs[so].init[sf], (size_t)ty->size);
    } else storeAt(enc(o, 0), ty, -1, 0, args[k], l);
  }
  for (size_t k = 0; k < args.size(); k++) { save.push_back({F.params[k], varObj[F.params[k]]}); varObj[F.params[k]] = po[k]; }
  for (int v : F.temps) fresh(v);
  for (int v : F.locals) { save.push_back({v, varObj[v]}); varObj[v] = -1; }
  if (F.retVar >= 0) fresh(F.retVar);
  int b = 0;
  while (true) {
    if (++steps > maxSteps) throw Halt{RunEnd::StepLimit};
    if (keepTrace) trace.push_back({f, b});
    if (onBlock) onBlock(f, b);
    const Block& B = F.blocks[b];
    for (auto& i : B.ins) exec(i);
    steps += B.ins.size() / 4;
    if (B.term == TermK::Jump) b = B.succ[0];
    else if (B.term == TermK::Br) b = B.succ[truth(eval(B.cond)) ? 0 : 1];
    else if (B.term == TermK::Switch) {
      CVal v = eval(B.cond);
      size_t k = 0;
      while (k < B.cases.size() && B.cases[k] != v.i) k++;
      b = B.succ[k];
    } else break;
  }
  int ret = F.retVar >= 0 ? varObj[F.retVar] : -1;
  for (auto& s : save) {
    int o = varObj[s.first];
    if (o >= 0 && o != ret) { objs[o].alive = false; objs[o].bytes.clear(); objs[o].init.clear(); objs[o].bytes.shrink_to_fit(); objs[o].init.shrink_to_fit(); }
    varObj[s.first] = s.second;
  }
  if (ret >= 0) objs[ret].alive = false;
  depth--;
  return ret;
}

RunEnd Interp::run() {
  objs.clear(); used.clear(); trace.clear(); out.clear(); lastAlloc.clear();
  steps = nextInput = allocs = 0;
  depth = 0;
  err.kind = AK::Count;
  varObj.assign(P.unit->vars.size(), -1);
  try {
    for (size_t f = 0; f < P.funcs.size(); f++) { int o = alloc(1, -1); objs[o].fn = (int)f; }
    for (auto& v : P.unit->vars) if (v->global) {
      int o = alloc(std::max<i64>(v->ty->size, 1), v->id);
      varObj[v->id] = o;
      std::fill(objs[o].bytes.begin(), objs[o].bytes.end(), 0);
      std::fill(objs[o].init.begin(), objs[o].init.end(), 0xFF);
    }
    if (P.mainFn < 0) return RunEnd::Unsupported;
    function(P.initFn, {}, Loc{});
    for (auto& v : P.unit->vars) if (v->global && v->readOnly) objs[varObj[v->id]].readOnly = true;
    steps = 0;
    std::vector<CVal> args;
    for (int p : P.funcs[P.mainFn].params) { CVal v; (void)p; args.push_back(v); }
    int r = function(P.mainFn, args, Loc{});
    if (r >= 0) { CVal v; if (readScalar(r, 0, P.var(P.funcs[P.mainFn].retVar).ty, -1, 0, v)) exitCode = v.i; }
    for (auto& o : objs) if (o.heap && o.alive) { err = {AK::Leak, Loc{}, ""}; }
    return RunEnd::Returned;
  } catch (Halt& h) {
    return h.end;
  }
}

}  // namespace ws
