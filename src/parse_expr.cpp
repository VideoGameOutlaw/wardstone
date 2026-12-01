#include "parser.hpp"

namespace ws {

Expr* Parser::mkE(EK k, Type* ty, Loc l) {
  u.exprs.push_back(std::make_unique<Expr>());
  Expr* e = u.exprs.back().get();
  e->k = k;
  e->ty = ty;
  e->loc = l;
  return e;
}
Expr* Parser::intE(i128 v, Type* ty, Loc l) {
  Expr* e = mkE(EK::Int, ty, l);
  e->iv = v;
  return e;
}

Expr* Parser::rv(Expr* e) {
  if (e->ty->k == TK::Array) {
    Expr* d = mkE(EK::Decay, u.types.ptr(e->ty->elem), e->loc);
    d->a = e;
    return d;
  }
  if (e->ty->k == TK::Func) {
    Expr* d = mkE(EK::Addr, u.types.ptr(e->ty), e->loc);
    d->a = e;
    return d;
  }
  return e;
}

Expr* Parser::cast(Expr* e, Type* ty) {
  if (e->ty == ty) return e;
  if (e->k == EK::Int && ty->isInt() && ty->k != TK::Bool) {
    i128 m = pow2((int)ty->size * 8), v = ((e->iv % m) + m) % m;
    if (ty->sgn && v > ty->maxVal()) v -= m;
    return intE(v, ty, e->loc);
  }
  Expr* c = mkE(EK::Cast, ty, e->loc);
  c->a = e;
  return c;
}

Expr* Parser::promote(Expr* e) {
  if (!e->ty->isInt()) return e;
  bool bf = false;
  if (e->k == EK::Member && e->fld.bfOff >= 0) {
    // A bit-field narrower than int promotes to int whatever its signedness.
    bf = e->fld.bfW < 32 || (e->fld.bfW == 32 && e->ty->sgn);
    if (bf) return cast(e, u.types.Int);
  }
  if (e->ty->k == TK::Bool || e->ty->size < 4) return cast(e, u.types.Int);
  return e;
}

Type* Parser::usual(Expr*& a, Expr*& b) {
  auto& T_ = u.types;
  if (a->ty->k == TK::Float || b->ty->k == TK::Float) {
    Type* t = (a->ty->k == TK::Float && a->ty->size == 8) || (b->ty->k == TK::Float && b->ty->size == 8) ? T_.Double : T_.Float;
    a = cast(a, t);
    b = cast(b, t);
    return t;
  }
  a = promote(a);
  b = promote(b);
  Type *x = a->ty, *y = b->ty, *r;
  if (x->size == y->size) r = x->sgn ? (y->sgn ? x : y) : x;
  else r = x->size > y->size ? x : y;
  // canonical objects so that pointer equality of types is useful
  r = r->size == 8 ? (r->sgn ? T_.Long : T_.ULong) : (r->sgn ? T_.Int : T_.UInt);
  a = cast(a, r);
  b = cast(b, r);
  return r;
}

bool Parser::isNullConst(Expr* e) {
  if (e->k == EK::Cast && e->ty->isPtr() && e->ty->elem->k == TK::Void) e = e->a;
  i128 v;
  return e->ty->isInt() && fold(e, v) && v == 0;
}

Expr* Parser::coerce(Expr* e, Type* ty, const char* what) {
  if (ty->k == TK::Void || e->ty->k == TK::Void) fail(e->loc, std::string("cannot ") + what + " with a void value");
  if (ty->isArith() && e->ty->isArith()) return cast(e, ty);
  if (ty->k == TK::Bool && e->ty->isPtr()) return cast(e, ty);
  if (ty->isPtr() && e->ty->isPtr()) {
    bool v = ty->elem->k == TK::Void || e->ty->elem->k == TK::Void;
    bool chars = ty->elem->k == TK::Int && e->ty->elem->k == TK::Int && ty->elem->size == 1 && e->ty->elem->size == 1;
    if (!v && !chars && !sameType(ty, e->ty)) fail(e->loc, std::string("cannot ") + what + " '" + typeName(ty) + "' from '" + typeName(e->ty) + "' without a cast");
    return cast(e, ty);
  }
  if (ty->isPtr() && isNullConst(e)) return cast(e, ty);
  if (ty->k == TK::Struct && sameType(ty, e->ty)) return e;
  fail(e->loc, std::string("cannot ") + what + " '" + typeName(ty) + "' from '" + typeName(e->ty) + "'");
}

Expr* Parser::boolE(Expr* e) {
  if (!e->ty->isScalar()) fail(e->loc, "expected a scalar condition");
  return e;
}

Expr* Parser::expr() {
  Deep d(*this);
  Expr* e = assign();
  while (is(",")) {
    Loc l = tok().loc;
    p++;
    Expr* r = assign();
    Expr* c = mkE(EK::Comma, nullptr, l);
    c->a = e;
    c->b = rv(r);
    c->ty = c->b->ty;
    e = c;
  }
  return e;
}

Expr* Parser::assign() {
  Deep d(*this);
  Expr* l = cond();
  static const std::map<std::string, Op> ops = {{"+=", Op::Add}, {"-=", Op::Sub}, {"*=", Op::Mul}, {"/=", Op::Div}, {"%=", Op::Mod},
    {"<<=", Op::Shl}, {">>=", Op::Shr}, {"&=", Op::And}, {"|=", Op::Or}, {"^=", Op::Xor}};
  if (tok().k != T::Punct) return l;
  Loc loc = tok().loc;
  if (is("=")) {
    p++;
    if (!l->lv || l->ty->k == TK::Array) fail(loc, "left side of = is not assignable");
    Expr* r = rv(assign());
    Expr* e = mkE(EK::Assign, l->ty, loc);
    e->a = l;
    e->b = coerce(r, l->ty, "assign");
    return e;
  }
  auto it = ops.find(tok().s);
  if (it == ops.end()) return l;
  p++;
  if (!l->lv || !l->ty->isScalar()) fail(loc, "left side of a compound assignment is not assignable");
  Expr* r = rv(assign());
  Expr* e = mkE(EK::OpAssign, l->ty, loc);
  e->a = l;
  e->op = it->second;
  if (l->ty->isPtr()) {
    if ((e->op != Op::Add && e->op != Op::Sub) || !r->ty->isInt()) fail(loc, "bad pointer arithmetic");
    if (l->ty->elem->size <= 0 || l->ty->elem->k == TK::Func) fail(loc, "arithmetic on this pointer type");
    e->b = cast(r, u.types.Long);
    e->opTy = l->ty;
  } else {
    // Typecheck l op r through the ordinary rules, then keep the pieces.
    Expr* bin = mkBin(e->op, l, r, loc);
    e->opTy = bin->ty;
    e->b = bin->b;
  }
  return e;
}

Expr* Parser::cond() {
  Deep d(*this);
  Expr* c = binary(0);
  if (!is("?")) return c;
  Loc l = tok().loc;
  p++;
  c = boolE(rv(c));
  Expr* a = rv(expr());
  need(":");
  Expr* b = rv(cond());
  Type* ty;
  if (a->ty->isArith() && b->ty->isArith()) ty = usual(a, b);
  else if (a->ty->k == TK::Void && b->ty->k == TK::Void) ty = a->ty;
  else if (a->ty->k == TK::Struct && sameType(a->ty, b->ty)) ty = a->ty;
  else if (a->ty->isPtr() && isNullConst(b)) { ty = a->ty; b = cast(b, ty); }
  else if (b->ty->isPtr() && isNullConst(a)) { ty = b->ty; a = cast(a, ty); }
  else if (a->ty->isPtr() && b->ty->isPtr()) {
    if (a->ty->elem->k == TK::Void) ty = a->ty;
    else if (b->ty->elem->k == TK::Void) ty = b->ty;
    else if (sameType(a->ty, b->ty)) ty = a->ty;
    else fail(l, "branches of ?: have different pointer types");
    a = cast(a, ty);
    b = cast(b, ty);
  } else fail(l, "branches of ?: have incompatible types");
  Expr* e = mkE(EK::Cond, ty, l);
  e->a = c;
  e->b = a;
  e->c = b;
  return e;
}

Expr* Parser::binary(int prec) {
  static const std::vector<std::vector<std::string>> lv = {{"||"}, {"&&"}, {"|"}, {"^"}, {"&"}, {"==", "!="}, {"<", ">", "<=", ">="}, {"<<", ">>"}, {"+", "-"}, {"*", "/", "%"}};
  static const std::map<std::string, Op> ops = {{"|", Op::Or}, {"^", Op::Xor}, {"&", Op::And}, {"==", Op::Eq}, {"!=", Op::Ne}, {"<", Op::Lt}, {">", Op::Gt},
    {"<=", Op::Le}, {">=", Op::Ge}, {"<<", Op::Shl}, {">>", Op::Shr}, {"+", Op::Add}, {"-", Op::Sub}, {"*", Op::Mul}, {"/", Op::Div}, {"%", Op::Mod}};
  if (prec == (int)lv.size()) return castE();
  Expr* a = binary(prec + 1);
  while (tok().k == T::Punct) {
    bool hit = false;
    for (auto& s : lv[prec]) hit |= s == tok().s;
    if (!hit) break;
    std::string s = tok().s;
    Loc l = tok().loc;
    p++;
    Expr* b = binary(prec + 1);
    if (prec < 2) {
      Expr* e = mkE(prec == 0 ? EK::LOr : EK::LAnd, u.types.Int, l);
      e->a = boolE(rv(a));
      e->b = boolE(rv(b));
      a = e;
    } else a = mkBin(ops.at(s), rv(a), rv(b), l);
  }
  return a;
}

Expr* Parser::mkBin(Op op, Expr* a, Expr* b, Loc l) {
  Expr* e = mkE(EK::Bin, u.types.Int, l);
  e->op = op;
  auto done = [&] { e->a = a; e->b = b; return e; };
  auto bad = [&]() { fail(l, std::string("operands of '") + opText(op) + "' have types '" + typeName(a->ty) + "' and '" + typeName(b->ty) + "'"); };
  auto arithPtr = [&](Expr* x) { if (x->ty->elem->k == TK::Func || x->ty->elem->k == TK::Void || x->ty->elem->size <= 0) fail(l, "arithmetic on a pointer to this type"); };
  switch (op) {
    case Op::Add: case Op::Sub:
      if (a->ty->isPtr() && b->ty->isInt()) { arithPtr(a); b = cast(b, u.types.Long); e->ty = a->ty; return done(); }
      if (op == Op::Add && a->ty->isInt() && b->ty->isPtr()) { std::swap(a, b); arithPtr(a); b = cast(b, u.types.Long); e->ty = a->ty; return done(); }
      if (op == Op::Sub && a->ty->isPtr() && b->ty->isPtr() && sameType(a->ty, b->ty)) { arithPtr(a); e->ty = u.types.Long; return done(); }
      [[fallthrough]];
    case Op::Mul: case Op::Div:
      if (!a->ty->isArith() || !b->ty->isArith()) bad();
      e->ty = usual(a, b);
      return done();
    case Op::Mod: case Op::And: case Op::Or: case Op::Xor:
      if (!a->ty->isInt() || !b->ty->isInt()) bad();
      e->ty = usual(a, b);
      return done();
    case Op::Shl: case Op::Shr:
      if (!a->ty->isInt() || !b->ty->isInt()) bad();
      a = promote(a);
      b = promote(b);
      e->ty = a->ty;
      return done();
    default:
      if (a->ty->isArith() && b->ty->isArith()) { usual(a, b); return done(); }
      if (a->ty->isPtr() && b->ty->isPtr()) {
        bool v = a->ty->elem->k == TK::Void || b->ty->elem->k == TK::Void;
        bool eq = op == Op::Eq || op == Op::Ne;
        if (!sameType(a->ty, b->ty) && !(v && eq)) bad();
        b = cast(b, a->ty);
        return done();
      }
      if ((op == Op::Eq || op == Op::Ne) && a->ty->isPtr() && isNullConst(b)) { b = cast(b, a->ty); return done(); }
      if ((op == Op::Eq || op == Op::Ne) && b->ty->isPtr() && isNullConst(a)) { a = cast(a, b->ty); return done(); }
      bad();
  }
  return e;
}

Expr* Parser::castE() {
  Deep d(*this);
  if (is("(") && startsType(1)) {
    Loc l = tok().loc;
    p++;
    Type* ty = typeName_();
    need(")");
    if (is("{")) {
      Var* v = newVar("<literal>", ty, l);
      if (!cur) fail(l, "file-scope compound literals are not supported");
      v->temp = true;
      v->addrTaken = true;
      initialiser(v);
      Expr* e = mkE(EK::CompoundLit, v->ty, l);
      e->lv = true;
      e->var = v;
      Expr* r = e;
      // allow postfix operators on it
      while (is(".") || is("[")) {
        if (eat(".")) r = member(r, ident(), l);
        else { p++; Expr* i = rv(expr()); need("]"); Expr* s = mkBin(Op::Add, rv(r), i, l); Expr* dd = mkE(EK::Deref, s->ty->elem, l); dd->a = s; dd->lv = true; r = dd; }
      }
      return r;
    }
    Expr* a = rv(castE());
    if (ty->k == TK::Void) { Expr* c = mkE(EK::Cast, ty, l); c->a = a; return c; }
    if (!ty->isScalar() || !a->ty->isScalar()) fail(l, "cast between these types");
    if ((ty->isPtr() && a->ty->k == TK::Float) || (ty->k == TK::Float && a->ty->isPtr())) fail(l, "cast between pointer and floating type");
    if (a->ty == ty) return a;
    Expr* c = mkE(EK::Cast, ty, l);
    c->a = a;
    return c;
  }
  return unary();
}

static void markAddr(Expr* e) {
  while (e->k == EK::Member) e = e->a;
  if (e->k == EK::Var || e->k == EK::CompoundLit) e->var->addrTaken = true;
}

Expr* Parser::unary() {
  Deep d(*this);
  Loc l = tok().loc;
  if (is("++") || is("--")) {
    bool inc = is("++");
    p++;
    Expr* a = unary();
    if (!a->lv || !a->ty->isScalar()) fail(l, "operand is not assignable");
    Expr* e = mkE(EK::IncDec, a->ty, l);
    e->a = a;
    e->op = inc ? Op::Add : Op::Sub;
    if (a->ty->isPtr() && (a->ty->elem->size <= 0 || a->ty->elem->k == TK::Func || a->ty->elem->k == TK::Void)) fail(l, "arithmetic on this pointer type");
    return e;
  }
  if (eat("&")) {
    Expr* a = castE();
    if (a->ty->k == TK::Func) { Expr* e = mkE(EK::Addr, u.types.ptr(a->ty), l); e->a = a; return e; }
    if (!a->lv) fail(l, "cannot take the address of this expression");
    if (a->k == EK::Member && a->fld.bfOff >= 0) fail(l, "cannot take the address of a bit-field");
    markAddr(a);
    Expr* e = mkE(EK::Addr, u.types.ptr(a->ty), l);
    e->a = a;
    return e;
  }
  if (eat("*")) {
    Expr* a = rv(castE());
    if (!a->ty->isPtr()) fail(l, "cannot dereference '" + typeName(a->ty) + "'");
    if (a->ty->elem->k == TK::Func) return a->k == EK::Addr ? a->a : [&] { Expr* e = mkE(EK::Deref, a->ty->elem, l); e->a = a; return e; }();
    if (a->ty->elem->k == TK::Void || a->ty->elem->size <= 0) fail(l, "cannot dereference a pointer to an incomplete type");
    Expr* e = mkE(EK::Deref, a->ty->elem, l);
    e->a = a;
    e->lv = true;
    return e;
  }
  if (eat("+")) { Expr* a = promote(rv(castE())); if (!a->ty->isArith()) fail(l, "bad operand of +"); return cast(a, a->ty); }
  if (eat("-")) {
    Expr* a = promote(rv(castE()));
    if (!a->ty->isArith()) fail(l, "bad operand of -");
    Expr* e = mkE(EK::Neg, a->ty, l);
    e->a = a;
    return e;
  }
  if (eat("~")) {
    Expr* a = promote(rv(castE()));
    if (!a->ty->isInt()) fail(l, "bad operand of ~");
    Expr* e = mkE(EK::BitNot, a->ty, l);
    e->a = a;
    return e;
  }
  if (eat("!")) {
    Expr* a = boolE(rv(castE()));
    Expr* e = mkE(EK::LNot, u.types.Int, l);
    e->a = a;
    return e;
  }
  if (isId("sizeof") || isId("_Alignof")) {
    bool al = isId("_Alignof");
    p++;
    Type* ty;
    if (is("(") && startsType(1)) { p++; ty = typeName_(); need(")"); }
    else ty = unary()->ty;
    if (ty->k == TK::Func || ty->size <= 0) fail(l, "sizeof an incomplete type");
    return intE(al ? ty->align : ty->size, u.types.ULong, l);
  }
  return postfix();
}

bool Parser::findField(Record* r, const std::string& n, Field& out) {
  for (auto& f : r->fields) {
    if (f.name == n) { out = f; return true; }
    if (f.name.empty() && f.ty->k == TK::Struct && findField(f.ty->rec, n, out)) { out.off += f.off; return true; }
  }
  return false;
}

Expr* Parser::member(Expr* e, const std::string& n, Loc l) {
  if (e->ty->k != TK::Struct) fail(l, "'" + typeName(e->ty) + "' has no fields");
  if (!e->ty->rec->complete) fail(l, "incomplete structure");
  Field f;
  if (!findField(e->ty->rec, n, f)) fail(l, "no field '" + n + "' in '" + typeName(e->ty) + "'");
  Expr* m = mkE(EK::Member, f.ty, l);
  m->a = e;
  m->fld = f;
  m->lv = e->lv;
  if (!e->lv && f.ty->k == TK::Array) fail(l, "array field of a temporary structure is not supported");
  return m;
}

Expr* Parser::call(Expr* f, Loc l) {
  Type* ft = f->ty;
  if (ft->isPtr() && ft->elem->k == TK::Func) ft = ft->elem;
  if (ft->k != TK::Func) fail(l, "called object is not a function");
  Expr* e = mkE(EK::Call, ft->elem, l);
  if (f->k == EK::Func) e->fn = f->fn;
  else {
    Expr* q = f;
    if (q->ty->k == TK::Func) q = q->k == EK::Deref ? q->a : rv(q);
    e->a = q;
  }
  while (!is(")")) {
    size_t i = e->args.size();
    Expr* a = rv(assign());
    if (i < ft->params.size()) a = coerce(a, ft->params[i], "pass");
    else if (ft->variadic || ft->noProto) {
      if (a->ty->k == TK::Float) a = cast(a, u.types.Double);
      else if (a->ty->isInt()) a = promote(a);
      else if (a->ty->k == TK::Void) fail(a->loc, "void argument");
    } else fail(a->loc, "too many arguments");
    e->args.push_back(a);
    if (!eat(",")) break;
  }
  need(")");
  if (e->args.size() < ft->params.size()) fail(l, "too few arguments");
  return e;
}

Expr* Parser::postfix() {
  Expr* e = primary();
  while (tok().k == T::Punct) {
    Loc l = tok().loc;
    if (eat("[")) {
      Expr* i = rv(expr());
      need("]");
      Expr* s = mkBin(Op::Add, rv(e), i, l);
      if (!s->ty->isPtr()) fail(l, "subscript of a non-pointer");
      e = mkE(EK::Deref, s->ty->elem, l);
      e->a = s;
      e->lv = true;
    } else if (eat("(")) {
      e = call(e, l);
    } else if (eat(".")) {
      e = member(e, ident(), l);
    } else if (eat("->")) {
      Expr* q = rv(e);
      if (!q->ty->isPtr()) fail(l, "-> on a non-pointer");
      Expr* dd = mkE(EK::Deref, q->ty->elem, l);
      dd->a = q;
      dd->lv = true;
      e = member(dd, ident(), l);
    } else if (is("++") || is("--")) {
      bool inc = is("++");
      p++;
      if (!e->lv || !e->ty->isScalar()) fail(l, "operand is not assignable");
      if (e->ty->isPtr() && (e->ty->elem->size <= 0 || e->ty->elem->k == TK::Func || e->ty->elem->k == TK::Void)) fail(l, "arithmetic on this pointer type");
      Expr* q = mkE(EK::IncDec, e->ty, l);
      q->a = e;
      q->op = inc ? Op::Add : Op::Sub;
      q->post = true;
      e = q;
    } else break;
  }
  return e;
}

Expr* Parser::strLit(const std::string& s, Loc l) {
  FuncDecl* c = cur;
  cur = nullptr;
  Var* v = newVar("\"" + s.substr(0, 24) + (s.size() > 24 ? "..." : "") + "\"", u.types.array(u.types.Char, (i64)s.size() + 1), l);
  cur = c;
  v->global = true;
  v->readOnly = true;
  v->hasInit = true;
  Type* ty = v->ty;
  addString(v, ty, 0, s);
  Expr* e = mkE(EK::Var, v->ty, l);
  e->var = v;
  e->lv = true;
  return e;
}

Expr* Parser::primary() {
  Deep d(*this);
  Token k = tok();
  if (k.k == T::Int) { p++; return intE(k.iv, k.ty, k.loc); }
  if (k.k == T::Float) { p++; Expr* e = mkE(EK::Float, k.ty, k.loc); e->fv = k.fv; return e; }
  if (k.k == T::Str) { p++; return strLit(k.s, k.loc); }
  if (eat("(")) { Expr* e = expr(); need(")"); return e; }
  if (k.k == T::Ident) {
    Sym* s = find(k.s);
    if (k.s == "_Generic") fail("_Generic is not supported");
    if (!s) fail("'" + k.s + "' is not declared");
    p++;
    if (s->k == Sym::EnumS) return intE(s->val, u.types.Int, k.loc);
    if (s->k == Sym::TypeS) fail(k.loc, "unexpected type name");
    if (s->k == Sym::FuncS) { Expr* e = mkE(EK::Func, s->fn->ty, k.loc); e->fn = s->fn->idx; return e; }
    Expr* e = mkE(EK::Var, s->var->ty, k.loc);
    e->var = s->var;
    e->lv = true;
    return e;
  }
  fail(k.k == T::End ? "unexpected end of file" : "unexpected '" + k.s + "'");
}

// --- unsequenced side effects -------------------------------------------------

namespace {
struct Eff { std::set<Var*> w, r; };  // side effects and value computations on named scalars
struct Haz {
  Unit& u;
  void clash(Loc l, const Eff& a, const Eff& b) {
    for (Var* v : a.w) if (b.w.count(v) || b.r.count(v)) { u.hazards.push_back({l, v->name}); return; }
    for (Var* v : b.w) if (a.r.count(v)) { u.hazards.push_back({l, v->name}); return; }
  }
  static Eff join(Eff a, const Eff& b) {
    a.w.insert(b.w.begin(), b.w.end());
    a.r.insert(b.r.begin(), b.r.end());
    return a;
  }
  Eff lval(Expr* e) {  // effects of computing the address only
    if (e->k == EK::Var || e->k == EK::CompoundLit) return {};
    if (e->k == EK::Member) return lval(e->a);
    return e->a ? go(e->a) : Eff{};
  }
  Eff go(Expr* e) {
    if (!e) return {};
    switch (e->k) {
      case EK::Var: { Eff f; if (e->ty->isScalar()) f.r.insert(e->var); return f; }
      case EK::Addr: case EK::Decay: return lval(e->a);
      case EK::Bin: { Eff a = go(e->a), b = go(e->b); clash(e->loc, a, b); return join(a, b); }
      case EK::LAnd: case EK::LOr: case EK::Comma: { Eff a = go(e->a); return join(a, go(e->b)); }
      case EK::Cond: { Eff a = go(e->a); return join(join(a, go(e->b)), go(e->c)); }
      case EK::Assign: case EK::OpAssign: {
        Eff a = lval(e->a), b = go(e->b);
        clash(e->loc, a, b);
        Eff r = join(a, b);
        if (e->a->k == EK::Var) {
          if (r.w.count(e->a->var)) u.hazards.push_back({e->loc, e->a->var->name});
          r.w.insert(e->a->var);
        }
        return r;
      }
      case EK::IncDec: {
        Eff a = lval(e->a);
        if (e->a->k == EK::Var) a.w.insert(e->a->var);
        return a;
      }
      case EK::Call: {
        Eff r = go(e->a);
        for (Expr* x : e->args) { Eff b = go(x); clash(x->loc, r, b); r = join(r, b); }
        return r;
      }
      case EK::Member: return go(e->a);
      default: return e->a ? go(e->a) : Eff{};
    }
  }
  void stmt(Stmt* s) {
    if (!s) return;
    if (s->e) go(s->e);
    if (s->e2) go(s->e2);
    for (Var* v : s->decls) for (auto& i : v->init) go(i.e);
    stmt(s->init);
    stmt(s->s1);
    stmt(s->s2);
    for (Stmt* x : s->body) stmt(x);
  }
};
}  // namespace

void findHazards(Unit& u) {
  Haz h{u};
  for (auto& f : u.funcs) h.stmt(f->body);
}

std::unique_ptr<Unit> parseUnit(const std::string& path, const std::string& text, const FrontOptions& o) {
  auto u = std::make_unique<Unit>();
  std::vector<Token> toks = preprocess(*u, path, text, o);
  const char* prelude =
    "int __wardstone_int(int,int);long __wardstone_long(long,long);double __wardstone_double(double,double);"
    "void __wardstone_check(int);void __wardstone_assume(int);int __wardstone_taint(void);void __wardstone_sink(int);";
  u->files.push_back("<wardstone>");
  u->fileText.push_back(prelude);
  std::vector<Token> pre = lexFile(*u, prelude, (int)u->files.size() - 1);
  pre.insert(pre.end(), toks.begin(), toks.end());
  Parser ps(*u, pre);
  ps.run();
  findHazards(*u);
  return u;
}

}  // namespace ws
