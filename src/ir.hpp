// The intermediate form: a control-flow graph over side-effect-free expression trees.
#pragma once
#include "ast.hpp"

namespace ws {

enum class XK : uint8_t { Const, FConst, AddrVar, FuncAddr, Load, Un, Bin, Cast, PtrAdd };

struct IExpr {
  XK k;
  Type* ty = nullptr;
  Loc loc;
  int id = 0;
  Op op = Op::Add;
  IExpr *a = nullptr, *b = nullptr;
  i128 iv = 0;       // constant value; byte offset of AddrVar and PtrAdd
  double fv = 0;
  int var = -1, fn = -1;
  i64 scale = 0;     // PtrAdd and pointer subtraction: element size
  i64 count = -1;    // PtrAdd into an array of known length
  bool strict = false;  // the result is accessed, so index == count is an error
  int bfOff = -1, bfW = 0;
};

enum class BI : uint8_t {
  None, Unknown, WsInt, WsLong, WsDouble, WsCheck, WsAssume, WsTaint, WsSink, Malloc, Calloc, Realloc, Free, Exit, Abort, Memcpy, Memmove,
  Memset, Memcmp, Strlen, Strcpy, Strncpy, Strcat, Strcmp, Strncmp, Strchr, Printf, Fprintf, Snprintf, Puts, Putchar, Getchar, Fgets, Abs, Labs,
  Atoi, Rand, Srand, Getenv, System, Sqrt, Fabs, Floor, Ceil, Sin, Cos, Exp, Log, Sqrtf, Fabsf, Isx, Tox
};
BI builtinOf(const std::string& name);

enum class IK : uint8_t { Store, Copy, Call, Begin, End, Zero, Check, Assume, Point };
struct Instr {
  IK k;
  Loc loc;
  int id = 0;
  IExpr *dst = nullptr, *src = nullptr;  // Store, Copy: addresses; Check/Assume: src
  Type* ty = nullptr;
  int bfOff = -1, bfW = 0;
  int var = -1;       // Begin, End, Zero; Call: temporary for the result
  int fn = -1;        // direct callee
  IExpr* fnp = nullptr;
  std::vector<IExpr*> args;
};

enum class TermK : uint8_t { Jump, Br, Switch, Ret, Stop };
struct Block {
  std::vector<Instr> ins;
  TermK term = TermK::Stop;
  IExpr* cond = nullptr;
  std::vector<int> succ;         // Br: true, false. Switch: cases then default
  std::vector<i128> cases;
  Loc loc, tloc;
};

struct Func {
  std::string name;
  int idx = -1;
  bool defined = false;
  BI bi = BI::None;
  Type* ty = nullptr;
  std::vector<int> params, locals, temps;  // variable ids; locals excludes params
  int retVar = -1;
  std::vector<Block> blocks;
  Loc loc;
  bool recursive = false;
  int scc = -1;
};

struct Program {
  std::unique_ptr<Unit> unit;
  std::vector<std::unique_ptr<IExpr>> exprs;
  std::vector<Func> funcs;  // same order as unit->funcs, then the initialiser
  int initFn = -1, mainFn = -1;
  int nextId = 1;
  const Var& var(int i) const { return *unit->vars[i]; }
  bool isReg(int v) const { const Var& x = var(v); return !x.global && !x.addrTaken && x.ty->isScalar(); }
  std::string locStr(Loc l) const;
};

Program lowerUnit(std::unique_ptr<Unit> u);
std::string dumpExpr(const Program& p, const IExpr* e);
std::string dumpCfg(const Program& p, bool dot);

}  // namespace ws
