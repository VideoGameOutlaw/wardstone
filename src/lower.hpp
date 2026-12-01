#pragma once
#include "ir.hpp"

namespace ws {

struct Lower {
  Program& P;
  Unit& U;
  Func* F = nullptr;
  int B = 0;
  struct ScopeVar { int var; };
  std::vector<int> active;  // variables whose lifetime is open at this point
  struct Target { int brk, cont; size_t nact; };
  std::vector<Target> targets;
  struct SwitchCtx { int block; Type* ty; std::vector<std::pair<i128, int>> cases; int def = -1; std::vector<int> act; };
  std::vector<SwitchCtx> switches;
  struct Goto { int block; std::string label; std::vector<int> act; Loc loc; };
  std::vector<Goto> gotos;
  struct Lab { int block; std::vector<int> act; };
  std::map<std::string, Lab> labels;

  Lower(Program& p) : P(p), U(*p.unit) {}

  IExpr* mk(XK k, Type* ty, Loc l);
  IExpr* konst(i128 v, Type* ty, Loc l);
  IExpr* addrVar(int v, Loc l);
  IExpr* load(IExpr* addr, Type* ty, Loc l, int bfOff = -1, int bfW = 0);
  IExpr* bin(Op op, IExpr* a, IExpr* b, Type* ty, Loc l);
  IExpr* castI(IExpr* a, Type* ty, Loc l);
  IExpr* loadVar(int v, Loc l);
  int temp(Type* ty, Loc l);
  Instr& emit(IK k, Loc l);
  void store(IExpr* addr, IExpr* v, Type* ty, Loc l, int bfOff = -1, int bfW = 0);
  IExpr* spill(IExpr* e, Loc l);
  int newBlock(Loc l);
  void jump(int to, Loc l);
  void br(IExpr* c, int t, int f, Loc l);
  void setBlock(int b) { B = b; }

  struct LV { IExpr* addr; int bfOff = -1, bfW = 0; };
  LV lval(Expr* e, bool access);
  IExpr* value(Expr* e, bool want = true);
  IExpr* agg(Expr* e);  // address of a structure value
  IExpr* call(Expr* e, bool want);
  void cond(Expr* e, int t, int f);
  void effect(Expr* e);
  bool side(Expr* e);
  IExpr* ptrAdd(Expr* base, Expr* idx, bool neg, bool strict, Type* ty, Loc l);
  void initVar(Var* v, bool begin);

  void stmt(Stmt* s);
  void endTo(size_t n, Loc l);
  void fix(int block, const std::vector<int>& from, const std::vector<int>& to, Loc l);
  void function(FuncDecl* f);
  void globals();
};

}  // namespace ws
