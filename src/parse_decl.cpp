#include "parser.hpp"

namespace ws {

void Parser::need(const char* s) {
  if (!eat(s)) fail(std::string("expected '") + s + "'" + (tok().k == T::End ? " before end of file" : " before '" + tok().s + "'"));
}
std::string Parser::ident() {
  if (tok().k != T::Ident) fail("expected a name");
  return t[p++].s;
}

Parser::Sym* Parser::find(const std::string& n) {
  for (int i = (int)scopes.size() - 1; i >= 0; i--) {
    auto it = scopes[i].find(n);
    if (it != scopes[i].end()) return &it->second;
  }
  return nullptr;
}

Var* Parser::newVar(const std::string& n, Type* ty, Loc l) {
  u.vars.push_back(std::make_unique<Var>());
  Var* v = u.vars.back().get();
  v->name = n; v->ty = ty; v->loc = l;
  v->id = (int)u.vars.size() - 1;
  v->owner = cur ? cur->idx : -1;
  return v;
}

FuncDecl* Parser::declareFunc(const std::string& n, Type* ty, Loc l) {
  if (ty->elem->k == TK::Array || ty->elem->k == TK::Func) fail(l, "bad return type");
  auto it = funcIdx.find(n);
  FuncDecl* f;
  if (it != funcIdx.end()) {
    f = u.funcs[it->second].get();
    if (!sameType(f->ty, ty)) fail(l, "conflicting declaration of '" + n + "'");
    if (f->ty->noProto) f->ty = ty;
  } else {
    u.funcs.push_back(std::make_unique<FuncDecl>());
    f = u.funcs.back().get();
    f->name = n; f->ty = ty; f->loc = l;
    f->idx = (int)u.funcs.size() - 1;
    funcIdx[n] = f->idx;
  }
  Sym s{Sym::FuncS, nullptr, f, ty, 0};
  scopes[0][n] = s;
  return f;
}

static const std::set<std::string> typeWords = {"void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool",
  "struct", "union", "enum", "const", "volatile", "static", "extern", "typedef", "register", "inline", "auto", "restrict", "_Noreturn",
  "__inline", "__restrict", "_Alignas", "_Atomic", "_Thread_local", "_Complex"};

bool Parser::startsType(int k) {
  if (tok(k).k != T::Ident) return false;
  if (typeWords.count(tok(k).s)) return true;
  Sym* s = find(tok(k).s);
  return s && s->k == Sym::TypeS;
}

Parser::Spec Parser::specifiers() {
  Spec sp{nullptr};
  int nlong = 0, nshort = 0, sgn = 0, uns = 0, chr = 0, in = 0, flt = 0, dbl = 0, vd = 0, bl = 0, other = 0;
  Type* ty = nullptr;
  Loc l = tok().loc;
  while (tok().k == T::Ident) {
    const std::string s = tok().s;
    if (s == "typedef") sp.isTypedef = true;
    else if (s == "static") sp.isStatic = true;
    else if (s == "extern") sp.isExtern = true;
    else if (s == "const") sp.isConst = true;
    else if (s == "volatile") fail("volatile is not supported");
    else if (s == "_Alignas" || s == "_Atomic" || s == "_Thread_local" || s == "_Complex") fail(s + " is not supported");
    else if (s == "register" || s == "inline" || s == "auto" || s == "restrict" || s == "__inline" || s == "__restrict" || s == "_Noreturn") {}
    else if (s == "long") nlong++;
    else if (s == "short") nshort++;
    else if (s == "signed") sgn++;
    else if (s == "unsigned") uns++;
    else if (s == "char") chr++;
    else if (s == "int") in++;
    else if (s == "float") flt++;
    else if (s == "double") dbl++;
    else if (s == "void") vd++;
    else if (s == "_Bool") bl++;
    else if (s == "struct" || s == "union" || s == "enum") {
      p++;
      ty = s == "enum" ? enumSpec() : structSpec(s == "union");
      other++;
      continue;
    } else {
      if (ty || nlong || nshort || sgn || uns || chr || in || flt || dbl || vd || bl) break;
      Sym* y = find(s);
      if (!y || y->k != Sym::TypeS) break;
      ty = y->ty;
      other++;
    }
    p++;
  }
  auto& T_ = u.types;
  int basic = nlong + nshort + sgn + uns + chr + in + flt + dbl + vd + bl;
  if (other > 1 || (other && basic)) fail(l, "conflicting type specifiers");
  if (!ty) {
    if (!basic) fail(l, "expected a type");
    if (sgn + uns > 1 || chr + flt + dbl + vd + bl > 1 || nshort > 1 || nlong > 2 || (nshort && nlong) || in > 1) fail(l, "conflicting type specifiers");
    if (vd) ty = T_.Void;
    else if (bl) ty = T_.Bool;
    else if (flt) ty = T_.Float;
    else if (dbl) { if (nlong) fail(l, "long double is not supported"); ty = T_.Double; }
    else if (chr) ty = uns ? T_.UChar : sgn ? T_.SChar : T_.Char;
    else if (nshort) ty = uns ? T_.UShort : T_.Short;
    else if (nlong) ty = uns ? T_.ULong : T_.Long;
    else ty = uns ? T_.UInt : T_.Int;
    if ((vd || bl || flt || dbl) && (sgn || uns || nshort || in || (nlong && !dbl))) fail(l, "conflicting type specifiers");
  }
  sp.ty = ty;
  return sp;
}

Type* Parser::structSpec(bool isUnion) {
  Deep d(*this);
  Loc l = tok().loc;
  std::string tag;
  if (tok().k == T::Ident) tag = ident();
  Type* ty = nullptr;
  if (!tag.empty()) {
    if (is("{") || is(";")) {
      auto it = tags.back().find(tag);
      if (it != tags.back().end()) ty = it->second;
    } else {
      for (int i = (int)tags.size() - 1; i >= 0 && !ty; i--) {
        auto it = tags[i].find(tag);
        if (it != tags[i].end()) ty = it->second;
      }
    }
    if (ty && (ty->k != TK::Struct || ty->rec->isUnion != isUnion)) fail(l, "'" + tag + "' is a different kind of tag");
  }
  if (!ty) {
    ty = u.types.record(tag, isUnion);
    if (!tag.empty()) tags.back()[tag] = ty;
  }
  if (!is("{")) {
    if (tag.empty()) fail("expected a structure body");
    return ty;
  }
  if (ty->rec->complete) fail(l, "redefinition of '" + tag + "'");
  p++;
  std::vector<Field> fs;
  while (!eat("}")) {
    if (tok().k == T::Annot) { p++; continue; }
    Spec sp = specifiers();
    if (eat(";")) {
      if (sp.ty->k == TK::Struct && sp.ty->rec->tag.empty()) { Field f; f.ty = sp.ty; fs.push_back(f); continue; }
      fail("declaration declares nothing");
    }
    do {
      std::string n;
      Loc nl = tok().loc;
      Type* ft = sp.ty;
      if (!is(":")) ft = declarator(sp.ty, n, nullptr, nl);
      Field f;
      f.name = n;
      f.ty = ft;
      if (ft->k == TK::Func) fail(nl, "a field cannot be a function");
      if (eat(":")) {
        if (!ft->isInt()) fail(nl, "bit-field needs an integer type");
        i128 w = constExpr();
        if (w < 0 || w > ft->size * 8 || (w > 1 && ft->k == TK::Bool) || (w == 0 && !n.empty())) fail(nl, "bad bit-field width");
        f.bfOff = 0;
        f.bfW = (int)w;
      } else if (n.empty()) fail(nl, "expected a field name");
      for (auto& g : fs) if (!n.empty() && g.name == n) fail(nl, "duplicate field '" + n + "'");
      fs.push_back(f);
    } while (eat(","));
    need(";");
  }
  ty->rec->fields = fs;
  u.types.layout(ty, l);
  return ty;
}

Type* Parser::enumSpec() {
  std::string tag;
  if (tok().k == T::Ident) tag = ident();
  if (!eat("{")) {
    for (int i = (int)tags.size() - 1; i >= 0; i--) if (tags[i].count(tag)) return u.types.Int;
    fail("unknown enum");
  }
  if (!tag.empty()) tags.back()[tag] = u.types.Int;
  i128 v = 0;
  while (!eat("}")) {
    Loc l = tok().loc;
    std::string n = ident();
    if (eat("=")) v = constExpr();
    if (v < u.types.Int->minVal() || v > u.types.Int->maxVal()) fail(l, "enumerator does not fit in int");
    scopes.back()[n] = Sym{Sym::EnumS, nullptr, nullptr, u.types.Int, v};
    v++;
    if (!eat(",")) { need("}"); break; }
  }
  return u.types.Int;
}

Type* Parser::declarator(Type* base, std::string& name, std::vector<std::pair<std::string, Type*>>* params, Loc& nl) {
  Deep d(*this);
  while (eat("*")) {
    base = u.types.ptr(base);
    while (isId("const") || isId("restrict") || isId("__restrict")) p++;
    if (isId("volatile")) fail("volatile is not supported");
  }
  if (is("(") && !startsType(1) && !is(")", 1)) {
    // Parenthesised declarator: parse it again once the suffix is known.
    p++;
    size_t save = p;
    int nest = 1;
    while (nest) {
      if (tok().k == T::End) fail("unterminated declarator");
      if (is("(")) nest++;
      if (is(")")) nest--;
      p++;
    }
    Type* full = declSuffix(base, params);
    size_t end = p;
    p = save;
    std::vector<std::pair<std::string, Type*>>* inner = is("*") ? nullptr : params;
    if (is("*") && params) params->clear();
    Type* r = declarator(full, name, inner, nl);
    need(")");
    p = end;
    return r;
  }
  nl = tok().loc;
  if (tok().k == T::Ident && !typeWords.count(tok().s)) name = ident();
  return declSuffix(base, params);
}

Type* Parser::declSuffix(Type* base, std::vector<std::pair<std::string, Type*>>* params) {
  Deep d(*this);
  if (eat("[")) {
    i64 n = -1;
    if (isId("static")) p++;
    if (!is("]")) {
      i128 v = constExpr();
      if (v <= 0 || v > 100000000) fail("array size must be between 1 and 100000000");
      n = (i64)v;
    }
    need("]");
    Type* e = declSuffix(base, nullptr);
    if (e->k == TK::Func || e->k == TK::Void || (e->k == TK::Array && e->count < 0) || (e->k == TK::Struct && !e->rec->complete)) fail("bad array element type");
    if (n > 0 && (i128)e->size * n > 100000000) fail("object is too large");
    return u.types.array(e, n);
  }
  if (eat("(")) {
    std::vector<Type*> ps;
    bool var = false, noProto = false;
    if (is(")")) noProto = true;
    else if (isId("void") && is(")", 1)) p++;
    else {
      while (true) {
        if (eat("...")) { var = true; break; }
        Spec sp = specifiers();
        std::string n;
        Loc nl;
        Type* pt = declarator(sp.ty, n, nullptr, nl);
        if (pt->k == TK::Array) pt = u.types.ptr(pt->elem);
        if (pt->k == TK::Func) pt = u.types.ptr(pt);
        if (pt->k == TK::Void) fail(nl, "parameter has type void");
        ps.push_back(pt);
        if (params) params->push_back({n, pt});
        if (!eat(",")) break;
      }
    }
    need(")");
    if (is("(") || is("[")) fail("a function cannot return a function or an array");
    return u.types.func(base, ps, var, noProto);
  }
  return base;
}

Type* Parser::typeName_() {
  Spec sp = specifiers();
  std::string n;
  Loc nl;
  Type* ty = declarator(sp.ty, n, nullptr, nl);
  if (!n.empty()) fail(nl, "unexpected name in a type");
  return ty;
}

i128 Parser::constExpr() {
  Loc l = tok().loc;
  Expr* e = cond();
  i128 v;
  if (!e->ty->isInt() || !fold(e, v)) fail(l, "expected an integer constant expression");
  return v;
}

static i128 wrapTo(i128 v, Type* ty) {
  if (ty->k == TK::Bool) return v != 0;
  i128 m = pow2((int)ty->size * 8);
  v = ((v % m) + m) % m;
  if (ty->sgn && v > ty->maxVal()) v -= m;
  return v;
}

bool Parser::fold(Expr* e, i128& v) {
  i128 a, b;
  switch (e->k) {
    case EK::Int: v = e->iv; return true;
    case EK::Cast:
      if (!e->ty->isInt()) return false;
      if (e->a->k == EK::Float) { v = wrapTo((i128)e->a->fv, e->ty); return e->a->fv > -1e18 && e->a->fv < 1e18; }
      if (!e->a->ty->isInt() || !fold(e->a, a)) return false;
      v = wrapTo(a, e->ty);
      return true;
    case EK::Neg: if (!e->ty->isInt() || !fold(e->a, a)) return false; v = wrapTo(-a, e->ty); return true;
    case EK::BitNot: if (!fold(e->a, a)) return false; v = wrapTo(~a, e->ty); return true;
    case EK::LNot: if (!fold(e->a, a)) return false; v = !a; return true;
    case EK::Cond: if (!fold(e->a, a)) return false; return fold(a ? e->b : e->c, v);
    case EK::LAnd: if (!fold(e->a, a)) return false; if (!a) { v = 0; return true; } if (!fold(e->b, b)) return false; v = b != 0; return true;
    case EK::LOr: if (!fold(e->a, a)) return false; if (a) { v = 1; return true; } if (!fold(e->b, b)) return false; v = b != 0; return true;
    case EK::Bin: {
      if (!e->a->ty->isInt() || !e->b->ty->isInt() || !fold(e->a, a) || !fold(e->b, b)) return false;
      i128 r = 0;
      switch (e->op) {
        case Op::Add: r = a + b; break; case Op::Sub: r = a - b; break; case Op::Mul: r = a * b; break;
        case Op::Div: if (!b) return false; r = a / b; break; case Op::Mod: if (!b) return false; r = a % b; break;
        case Op::Shl: if (b < 0 || b >= e->ty->size * 8 || a < 0) return false; r = a << (int)b; break;
        case Op::Shr: if (b < 0 || b >= e->ty->size * 8) return false; r = a >> (int)b; break;
        case Op::And: r = a & b; break; case Op::Or: r = a | b; break; case Op::Xor: r = a ^ b; break;
        case Op::Lt: r = a < b; break; case Op::Le: r = a <= b; break; case Op::Gt: r = a > b; break; case Op::Ge: r = a >= b; break;
        case Op::Eq: r = a == b; break; case Op::Ne: r = a != b; break; default: return false;
      }
      v = wrapTo(r, e->ty);
      return e->ty->sgn ? v == r : true;
    }
    default: return false;
  }
}

void Parser::addString(Var* v, Type*& ty, i64 off, const std::string& s) {
  i64 n = ty->count < 0 ? (i64)s.size() + 1 : ty->count;
  if (ty->count < 0) ty = u.types.array(ty->elem, n);
  if ((i64)s.size() > n) fail("string does not fit in the array");
  for (i64 i = 0; i < (i64)s.size() && i < n; i++)
    if (s[i]) v->init.push_back({off + i, ty->elem, -1, 0, cast(intE((signed char)s[i], u.types.Int, tok().loc), ty->elem)});
}

static bool isCharArray(Type* t) { return t->k == TK::Array && t->elem->k == TK::Int && t->elem->size == 1; }

bool Parser::initInto(Var* v, Type* ty, i64 off, int bfOff, int bfW, Expr* pre) {
  Deep d(*this);
  if (!pre && is("{")) {
    if (ty->isAgg()) {
      if (isCharArray(ty) && tok(1).k == T::Str && (is("}", 2) || (is(",", 2) && is("}", 3)))) {
        Type* t2 = ty;
        addString(v, t2, off, tok(1).s);
        p += is(",", 2) ? 4 : 3;
        return true;
      }
      p++;
      Type* t2 = ty;
      initList(v, t2, off, true);
      return true;
    }
    p++;
    initInto(v, ty, off, bfOff, bfW, nullptr);
    eat(",");
    need("}");
    return true;
  }
  if (!pre && isCharArray(ty) && tok().k == T::Str) {
    Type* t2 = ty;
    addString(v, t2, off, tok().s);
    p++;
    return true;
  }
  Expr* e = pre ? pre : assign();
  if (ty->k == TK::Struct && e->ty->k == TK::Struct && sameType(ty, e->ty)) {
    v->init.push_back({off, ty, -1, 0, e});
    return true;
  }
  if (ty->isAgg()) {  // brace elision
    if (ty->k == TK::Struct) {
      auto fields = ty->rec->fields;
      for (size_t i = 0; i < fields.size(); i++) {
        auto& f = fields[i];
        if (i && (is("}") || !is(",") || is("}", 1) )) break;
        if (i) p++;
        initInto(v, f.ty, off + f.off, f.bfOff, f.bfW, i ? nullptr : e);
        if (ty->rec->isUnion) break;
      }
    } else {
      for (i64 i = 0; i < ty->count; i++) {
        if (i && (is("}") || !is(",") || is("}", 1))) break;
        if (i) p++;
        initInto(v, ty->elem, off + i * ty->elem->size, -1, 0, i ? nullptr : e);
      }
    }
    return true;
  }
  v->init.push_back({off, ty, bfOff, bfW, coerce(rv(e), ty, "initialise")});
  return true;
}

void Parser::initList(Var* v, Type*& ty, i64 off, bool) {
  i64 idx = 0, maxIdx = 0;
  while (!eat("}")) {
    if (ty->k == TK::Array) {
      if (is("[")) {
        p++;
        i128 k = constExpr();
        need("]");
        if (k < 0 || (ty->count >= 0 && k >= ty->count) || k > 10000000) fail("designator is out of range");
        idx = (i64)k;
        if (is(".") || is("[")) fail("nested designators are not supported");
        need("=");
      }
      if (ty->count >= 0 && idx >= ty->count) fail("too many initialisers");
      initInto(v, ty->elem, off + idx * ty->elem->size, -1, 0, nullptr);
      idx++;
      maxIdx = std::max(maxIdx, idx);
    } else {
      auto& fs = ty->rec->fields;
      if (eat(".")) {
        std::string n = ident();
        idx = -1;
        for (size_t i = 0; i < fs.size(); i++) if (fs[i].name == n) idx = (i64)i;
        if (idx < 0) fail("no field '" + n + "'");
        if (is(".") || is("[")) fail("nested designators are not supported");
        need("=");
      } else if (ty->rec->isUnion && idx > 0) fail("too many initialisers");
      if (idx >= (i64)fs.size()) fail("too many initialisers");
      Field f = fs[idx];
      initInto(v, f.ty, off + f.off, f.bfOff, f.bfW, nullptr);
      idx++;
    }
    if (!eat(",")) { need("}"); break; }
  }
  if (ty->k == TK::Array && ty->count < 0) {
    if (maxIdx == 0) fail("empty initialiser for an array of unknown size");
    ty = u.types.array(ty->elem, maxIdx);
  }
}

void Parser::initialiser(Var* v) {
  v->hasInit = true;
  if (isCharArray(v->ty) && tok().k == T::Str) { addString(v, v->ty, 0, tok().s); p++; return; }
  if (isCharArray(v->ty) && is("{") && tok(1).k == T::Str && is("}", 2)) { p++; addString(v, v->ty, 0, tok().s); p += 2; return; }
  if (v->ty->k == TK::Array) {
    if (!is("{")) fail("expected '{' to initialise an array");
    p++;
    initList(v, v->ty, 0, true);
    return;
  }
  if (v->ty->k == TK::Struct && !is("{")) {
    Expr* e = assign();
    if (!sameType(e->ty, v->ty)) fail("cannot initialise a structure from this expression");
    v->init.push_back({0, v->ty, -1, 0, e});
    return;
  }
  initInto(v, v->ty, 0, -1, 0, nullptr);
}

Stmt* Parser::localDecl() {
  Stmt* s = mk(SK::Decl, tok().loc);
  if (isId("_Static_assert")) {
    p++;
    need("(");
    Loc l = tok().loc;
    if (!constExpr()) fail(l, "static assertion failed");
    if (eat(",")) p++;
    need(")");
    need(";");
    return s;
  }
  Spec sp = specifiers();
  if (eat(";")) return s;
  do {
    std::string n;
    Loc nl;
    Type* ty = declarator(sp.ty, n, nullptr, nl);
    if (n.empty()) fail(nl, "expected a name");
    auto& sc = scopes.back();
    if (sp.isTypedef) { sc[n] = Sym{Sym::TypeS, nullptr, nullptr, ty, 0}; continue; }
    if (ty->k == TK::Func) { declareFunc(n, ty, nl); continue; }
    if (sc.count(n)) fail(nl, "redeclaration of '" + n + "'");
    if (ty->k == TK::Void) fail(nl, "variable '" + n + "' has type void");
    Var* v = newVar(n, ty, nl);
    if (sp.isExtern) fail(nl, "block-scope extern variables are not supported");
    if (sp.isStatic) { v->global = true; v->owner = -1; }
    sc[n] = Sym{Sym::VarS, v, nullptr, nullptr, 0};
    if (eat("=")) initialiser(v);
    if (v->ty->size <= 0) fail(nl, "variable '" + n + "' has incomplete type");
    if (!sp.isStatic) s->decls.push_back(v);
  } while (eat(","));
  need(";");
  return s;
}

void Parser::externalDecl() {
  if (tok().k == T::Annot) { p++; return; }
  if (eat(";")) return;
  if (isId("_Static_assert")) { localDecl(); return; }
  Spec sp = specifiers();
  if (eat(";")) return;
  bool first = true;
  do {
    std::string n;
    Loc nl;
    std::vector<std::pair<std::string, Type*>> params;
    Type* ty = declarator(sp.ty, n, &params, nl);
    if (n.empty()) fail(nl, "expected a name");
    if (sp.isTypedef) { scopes[0][n] = Sym{Sym::TypeS, nullptr, nullptr, ty, 0}; first = false; continue; }
    if (ty->k == TK::Func) {
      FuncDecl* f = declareFunc(n, ty, nl);
      if (first && is("{")) {
        if (f->body) fail(nl, "redefinition of '" + n + "'");
        if (ty->noProto) ty->noProto = false;
        f->ty = ty;
        if (ty->variadic) fail(nl, "defining variadic functions is not supported");
        f->loc = nl;
        cur = f;
        scopes.emplace_back();
        tags.emplace_back();
        for (size_t i = 0; i < params.size() && i < ty->params.size(); i++) {
          if (params[i].first.empty()) fail(nl, "parameter name omitted");
          if (params[i].second->size <= 0) fail(nl, "parameter has incomplete type");
          Var* v = newVar(params[i].first, params[i].second, nl);
          v->param = true;
          f->params.push_back(v);
          if (scopes.back().count(v->name)) fail(nl, "duplicate parameter '" + v->name + "'");
          scopes.back()[v->name] = Sym{Sym::VarS, v, nullptr, nullptr, 0};
        }
        f->body = compound();
        scopes.pop_back();
        tags.pop_back();
        cur = nullptr;
        return;
      }
      first = false;
      continue;
    }
    if (ty->k == TK::Void) fail(nl, "variable '" + n + "' has type void");
    Var* v;
    Sym* old = scopes[0].count(n) ? &scopes[0][n] : nullptr;
    if (old) {
      if (old->k != Sym::VarS || !sameType(old->var->ty, ty)) fail(nl, "conflicting declaration of '" + n + "'");
      v = old->var;
      if (v->ty->k == TK::Array && v->ty->count < 0) v->ty = ty;
    } else {
      v = newVar(n, ty, nl);
      v->global = true;
      v->isExtern = sp.isExtern;
      scopes[0][n] = Sym{Sym::VarS, v, nullptr, nullptr, 0};
    }
    if (!sp.isExtern) v->isExtern = false;
    if (eat("=")) {
      if (v->hasInit) fail(nl, "redefinition of '" + n + "'");
      v->isExtern = false;
      initialiser(v);
    }
    if (!v->isExtern && v->ty->size <= 0) fail(nl, "variable '" + n + "' has incomplete type");
    first = false;
  } while (eat(","));
  need(";");
}

void Parser::run() {
  scopes.emplace_back();
  tags.emplace_back();
  while (tok().k != T::End) externalDecl();
}

}  // namespace ws
