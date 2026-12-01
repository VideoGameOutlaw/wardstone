#include "parser.hpp"

namespace ws {

Stmt* Parser::mk(SK k, Loc l) {
  u.stmts.push_back(std::make_unique<Stmt>());
  Stmt* s = u.stmts.back().get();
  s->k = k;
  s->loc = l;
  return s;
}

Stmt* Parser::compound() {
  Deep d(*this);
  Stmt* s = mk(SK::Compound, tok().loc);
  need("{");
  scopes.emplace_back();
  tags.emplace_back();
  while (!eat("}")) {
    if (tok().k == T::End) fail("unterminated block");
    if ((startsType() && !is(":", 1)) || isId("_Static_assert")) s->body.push_back(localDecl());
    else s->body.push_back(stmt());
  }
  scopes.pop_back();
  tags.pop_back();
  return s;
}

// "//@ assert e;" and "//@ assume e;" reuse the C expression parser.
Stmt* Parser::annotation() {
  Token a = tok();
  std::string text = a.s;
  p++;
  std::vector<Token> ts = lexFile(u, text, a.loc.file);
  if (ts.empty() || ts[0].k != T::Ident || (ts[0].s != "assert" && ts[0].s != "assume")) return mk(SK::Empty, a.loc);
  for (auto& x : ts) { x.loc = a.loc; x.bol = false; }
  Token end;
  end.loc = a.loc;
  ts.push_back(end);
  std::vector<Token> save;
  save.swap(t);
  t = ts;
  size_t sp = p;
  p = 1;
  Stmt* s = mk(ts[0].s == "assert" ? SK::Assert : SK::Assume, a.loc);
  Expr* e = boolE(rv(expr()));
  eat(";");
  if (tok().k != T::End) fail("unexpected text in an annotation");
  s->e = e;
  t = save;
  p = sp;
  return s;
}

Stmt* Parser::stmt() {
  Deep d(*this);
  Loc l = tok().loc;
  if (tok().k == T::Annot) return annotation();
  if (is("{")) return compound();
  if (eat(";")) return mk(SK::Empty, l);
  if (tok().k == T::Ident) {
    if (is(":", 1) && !isId("default")) {
      Stmt* s = mk(SK::Label, l);
      s->label = ident();
      p++;
      s->s1 = is("}") ? mk(SK::Empty, l) : stmt();
      return s;
    }
    if (eatId("if")) {
      Stmt* s = mk(SK::If, l);
      need("(");
      s->e = boolE(rv(expr()));
      need(")");
      s->s1 = stmt();
      if (eatId("else")) s->s2 = stmt();
      return s;
    }
    if (eatId("while")) {
      Stmt* s = mk(SK::While, l);
      need("(");
      s->e = boolE(rv(expr()));
      need(")");
      loopKind.push_back(1);
      s->s1 = stmt();
      loopKind.pop_back();
      return s;
    }
    if (eatId("do")) {
      Stmt* s = mk(SK::Do, l);
      loopKind.push_back(1);
      s->s1 = stmt();
      loopKind.pop_back();
      if (!eatId("while")) fail("expected while");
      need("(");
      s->e = boolE(rv(expr()));
      need(")");
      need(";");
      return s;
    }
    if (eatId("for")) {
      Stmt* s = mk(SK::For, l);
      need("(");
      scopes.emplace_back();
      tags.emplace_back();
      if (startsType()) s->init = localDecl();
      else if (!eat(";")) { s->init = mk(SK::Expr, tok().loc); s->init->e = expr(); need(";"); }
      if (!is(";")) s->e = boolE(rv(expr()));
      need(";");
      if (!is(")")) s->e2 = expr();
      need(")");
      loopKind.push_back(1);
      s->s1 = stmt();
      loopKind.pop_back();
      scopes.pop_back();
      tags.pop_back();
      return s;
    }
    if (eatId("switch")) {
      Stmt* s = mk(SK::Switch, l);
      need("(");
      s->e = promote(rv(expr()));
      if (!s->e->ty->isInt()) fail(l, "switch needs an integer");
      need(")");
      loopKind.push_back(2);
      switchCases.emplace_back();
      s->s1 = stmt();
      switchCases.pop_back();
      loopKind.pop_back();
      return s;
    }
    if (isId("case") || isId("default")) {
      bool def = isId("default");
      p++;
      if (switchCases.empty()) fail(l, "case outside a switch");
      Stmt* s = mk(def ? SK::Default : SK::Case, l);
      if (!def) {
        s->lo = s->hi = constExpr();
        for (auto& c : switchCases.back()) if (s->lo == c.first) fail(l, "duplicate case value");
        switchCases.back().push_back({s->lo, s->hi});
      }
      need(":");
      s->s1 = is("}") ? mk(SK::Empty, l) : stmt();
      return s;
    }
    if (eatId("break")) { if (loopKind.empty()) fail(l, "break outside a loop or switch"); need(";"); return mk(SK::Break, l); }
    if (eatId("continue")) {
      bool in = false;
      for (int k : loopKind) in |= k == 1;
      if (!in) fail(l, "continue outside a loop");
      need(";");
      return mk(SK::Continue, l);
    }
    if (eatId("goto")) { Stmt* s = mk(SK::Goto, l); s->label = ident(); need(";"); return s; }
    if (eatId("return")) {
      Stmt* s = mk(SK::Return, l);
      if (!is(";")) {
        if (cur->ty->elem->k == TK::Void) fail(l, "void function returns a value");
        Expr* e = expr();
        if (cur->ty->elem->k == TK::Struct) {
          if (!sameType(e->ty, cur->ty->elem)) fail(l, "wrong return type");
          s->e = e;
        } else s->e = coerce(rv(e), cur->ty->elem, "return");
      }
      need(";");
      return s;
    }
    if (isId("asm") || isId("__asm__")) fail("inline assembly is not supported");
  }
  Stmt* s = mk(SK::Expr, l);
  s->e = expr();
  need(";");
  return s;
}

}  // namespace ws
