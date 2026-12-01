// Recursive-descent parser that checks types as it goes.
#pragma once
#include "ast.hpp"

namespace ws {

struct Parser {
  Unit& u;
  std::vector<Token> t;
  size_t p = 0;
  int depth = 0;
  struct Sym {
    enum K { VarS, FuncS, TypeS, EnumS } k;
    Var* var = nullptr;
    FuncDecl* fn = nullptr;
    Type* ty = nullptr;
    i128 val = 0;
  };
  std::vector<std::map<std::string, Sym>> scopes;
  std::vector<std::map<std::string, Type*>> tags;
  std::map<std::string, int> funcIdx;
  FuncDecl* cur = nullptr;
  int strCount = 0;
  std::vector<int> loopKind;  // 1 loop, 2 switch
  std::vector<std::vector<std::pair<i128, i128>>> switchCases;

  Parser(Unit& u_, std::vector<Token> toks) : u(u_), t(std::move(toks)) {}
  void run();

  // tokens
  const Token& tok(int k = 0) const { return t[std::min(p + k, t.size() - 1)]; }
  bool is(const char* s, int k = 0) const { return tok(k).k == T::Punct && tok(k).s == s; }
  bool isId(const char* s, int k = 0) const { return tok(k).k == T::Ident && tok(k).s == s; }
  bool eat(const char* s) { if (is(s)) { p++; return true; } return false; }
  bool eatId(const char* s) { if (isId(s)) { p++; return true; } return false; }
  void need(const char* s);
  std::string ident();
  [[noreturn]] void fail(const std::string& m) { throw CompileError(tok().loc, m); }
  [[noreturn]] void fail(Loc l, const std::string& m) { throw CompileError(l, m); }
  struct Deep {
    Parser& q;
    Deep(Parser& q_) : q(q_) { if (++q.depth > 220) q.fail("nesting is too deep"); }
    ~Deep() { q.depth--; }
  };

  Sym* find(const std::string& n);
  Var* newVar(const std::string& n, Type* ty, Loc l);
  FuncDecl* declareFunc(const std::string& n, Type* ty, Loc l);

  // declarations
  struct Spec { Type* ty; bool isTypedef = false, isStatic = false, isExtern = false, isConst = false; };
  bool startsType(int k = 0);
  Spec specifiers();
  Type* structSpec(bool isUnion);
  Type* enumSpec();
  Type* declarator(Type* base, std::string& name, std::vector<std::pair<std::string, Type*>>* params, Loc& nl);
  Type* declSuffix(Type* base, std::vector<std::pair<std::string, Type*>>* params);
  Type* typeName_();
  void externalDecl();
  Stmt* localDecl();
  void initialiser(Var* v);
  bool initInto(Var* v, Type* ty, i64 off, int bfOff, int bfW, Expr* pre);
  void initList(Var* v, Type*& ty, i64 off, bool braces);
  void addString(Var* v, Type*& ty, i64 off, const std::string& s);
  i128 constExpr();
  bool fold(Expr* e, i128& v);

  // statements
  Stmt* stmt();
  Stmt* compound();
  Stmt* mk(SK k, Loc l);
  Stmt* annotation();

  // expressions
  Expr* mkE(EK k, Type* ty, Loc l);
  Expr* intE(i128 v, Type* ty, Loc l);
  Expr* expr();
  Expr* assign();
  Expr* cond();
  Expr* binary(int prec);
  Expr* castE();
  Expr* unary();
  Expr* postfix();
  Expr* primary();
  Expr* strLit(const std::string& s, Loc l);
  Expr* rv(Expr* e);                 // lvalue conversion, array and function decay
  Expr* cast(Expr* e, Type* ty);     // inserts a cast if needed
  Expr* promote(Expr* e);
  Type* usual(Expr*& a, Expr*& b);
  Expr* coerce(Expr* e, Type* ty, const char* what);  // assignment conversion
  Expr* boolE(Expr* e);
  Expr* mkBin(Op op, Expr* a, Expr* b, Loc l);
  Expr* member(Expr* e, const std::string& n, Loc l);
  bool findField(Record* r, const std::string& n, Field& out);
  bool isNullConst(Expr* e);
  Expr* call(Expr* f, Loc l);
};

}  // namespace ws
