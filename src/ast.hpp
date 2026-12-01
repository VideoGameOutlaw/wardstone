// Types, tokens and the typed syntax tree.
#pragma once
#include "util.hpp"

namespace ws {

enum class TK : uint8_t { Void, Bool, Int, Float, Ptr, Array, Struct, Func };
struct Type;
struct Expr;
struct Stmt;

struct Field {
  std::string name;
  Type* ty = nullptr;
  i64 off = 0;           // byte offset of the field, or of its storage unit
  int bfOff = -1, bfW = 0;  // bit-field position inside the unit; bfOff < 0: ordinary
};
struct Record {
  std::string tag;
  bool isUnion = false, complete = false;
  std::vector<Field> fields;
};
struct Type {
  TK k = TK::Void;
  i64 size = 0;
  int align = 1;
  bool sgn = false;
  Type* elem = nullptr;  // pointee, element or return type
  i64 count = -1;
  Record* rec = nullptr;
  std::vector<Type*> params;
  bool variadic = false, noProto = false;
  bool isInt() const { return k == TK::Int || k == TK::Bool; }
  bool isArith() const { return isInt() || k == TK::Float; }
  bool isPtr() const { return k == TK::Ptr; }
  bool isScalar() const { return isArith() || isPtr(); }
  bool isAgg() const { return k == TK::Struct || k == TK::Array; }
  i128 minVal() const { return (k == TK::Bool || !sgn) ? (i128)0 : -pow2((int)size * 8 - 1); }
  i128 maxVal() const { return k == TK::Bool ? (i128)1 : pow2((int)size * 8 - (sgn ? 1 : 0)) - 1; }
};

struct Types {
  Types();
  Type *Void, *Bool, *Char, *SChar, *UChar, *Short, *UShort, *Int, *UInt, *Long, *ULong, *Float, *Double;
  Type* ptr(Type* t);
  Type* array(Type* t, i64 n);
  Type* func(Type* ret, std::vector<Type*> ps, bool variadic, bool noProto);
  Type* record(const std::string& tag, bool isUnion);
  void layout(Type* t, Loc loc);

 private:
  std::vector<std::unique_ptr<Type>> all;
  std::vector<std::unique_ptr<Record>> recs;
  Type* mk(TK k, i64 size, int align, bool sgn);
};
std::string typeName(const Type* t);
bool sameType(const Type* a, const Type* b);

enum class T : uint8_t { End, Ident, Int, Float, Str, Punct, Annot };
struct Token {
  T k = T::End;
  std::string s;  // spelling, or the decoded bytes of a string
  i128 iv = 0;
  double fv = 0;
  Type* ty = nullptr;
  Loc loc;
  bool space = false, bol = false;
  std::set<std::string> hide;  // macro names not to expand again
};

struct InitItem {
  i64 off;
  Type* ty;
  int bfOff, bfW;
  Expr* e;
};
struct Var {
  std::string name;
  Type* ty = nullptr;
  int id = -1;
  bool global = false, param = false, temp = false, addrTaken = false, readOnly = false;
  bool hasInit = false, isExtern = false;
  int owner = -1;  // function index for locals
  std::vector<InitItem> init;
  Loc loc;
};

enum class EK : uint8_t {
  Int, Float, Var, Func, Neg, BitNot, LNot, Deref, Addr, Bin, LAnd, LOr, Cond,
  Assign, OpAssign, IncDec, Comma, Call, Member, Cast, Decay, CompoundLit
};
enum class Op : uint8_t { Add, Sub, Mul, Div, Mod, Shl, Shr, And, Or, Xor, Lt, Le, Gt, Ge, Eq, Ne, Neg, BitNot, LNot };
const char* opText(Op);

struct Expr {
  EK k;
  Type* ty = nullptr;
  Loc loc;
  bool lv = false;
  Op op = Op::Add;
  Expr *a = nullptr, *b = nullptr, *c = nullptr;
  i128 iv = 0;
  double fv = 0;
  Var* var = nullptr;
  int fn = -1;
  Field fld;
  std::vector<Expr*> args;
  bool post = false;
  Type* opTy = nullptr;  // computation type of a compound assignment
};

enum class SK : uint8_t {
  Compound, Expr, If, While, Do, For, Switch, Case, Default, Break, Continue, Return, Goto, Label, Decl, Empty, Assert, Assume
};
struct Stmt {
  SK k;
  Loc loc;
  Expr *e = nullptr, *e2 = nullptr;
  Stmt *s1 = nullptr, *s2 = nullptr, *init = nullptr;
  std::vector<Stmt*> body;
  std::vector<Var*> decls;
  i128 lo = 0, hi = 0;
  std::string label;
};

struct FuncDecl {
  std::string name;
  Type* ty = nullptr;
  std::vector<Var*> params;
  Stmt* body = nullptr;
  Loc loc;
  int idx = -1;
};

struct Hazard { Loc loc; std::string what; };

struct Unit {
  Types types;
  std::vector<std::string> files;
  std::vector<std::string> fileText;
  std::vector<std::unique_ptr<Var>> vars;
  std::vector<std::unique_ptr<FuncDecl>> funcs;
  std::vector<std::unique_ptr<Expr>> exprs;
  std::vector<std::unique_ptr<Stmt>> stmts;
  std::vector<Hazard> hazards;
  std::vector<std::string> warnings;
};

struct FrontOptions {
  std::vector<std::string> includeDirs;
  std::vector<std::pair<std::string, std::string>> defines;
};

std::vector<Token> lexFile(Unit& u, const std::string& text, int file);
std::vector<Token> preprocess(Unit& u, const std::string& path, const std::string& text, const FrontOptions& o);
std::unique_ptr<Unit> parseUnit(const std::string& path, const std::string& text, const FrontOptions& o);
void findHazards(Unit& u);

}  // namespace ws
