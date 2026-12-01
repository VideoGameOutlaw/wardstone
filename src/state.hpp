// Abstract values, objects and states.
#pragma once
#include <array>
#include <functional>
#include "dom_int.hpp"
#include "ir.hpp"
#include "octagon.hpp"
#include "polyhedra.hpp"

namespace ws {

struct Tgt {
  int base;
  IntVal off;
};

struct Val {
  enum K : uint8_t { None, Int, Flt, Ptr } k = None;
  IntVal i;
  FloatVal f;
  std::vector<Tgt> t;      // sorted by base
  bool null = false, any = false;
  bool undef = false, taint = false;

  static Val ofInt(const IntVal& v) { Val r; r.k = Int; r.i = v; return r; }
  static Val ofFlt(const FloatVal& v) { Val r; r.k = Flt; r.f = v; return r; }
  static Val ptr(int base, const IntVal& off) { Val r; r.k = Ptr; r.t.push_back({base, off}); return r; }
  static Val nullPtr() { Val r; r.k = Ptr; r.null = true; return r; }
  bool noValue() const {
    return k == None || (k == Int && i.isBot()) || (k == Flt && f.isBot()) || (k == Ptr && t.empty() && !null && !any);
  }
  bool isBot() const { return noValue() && !undef; }
  bool leq(const Val& b) const;
  Val join(const Val& b) const;
  Val widen(const Val& b, const std::vector<i128>& thr) const;
  Val meet(const Val& b) const;
  std::string str(const std::function<std::string(int)>& baseName) const;
};
Val topOf(const Type* ty, int bfW = -1);
Val zeroOf(const Type* ty);

struct Cell {
  i64 off;   // in bits
  int w;     // in bits
  Type* ty;
  Val v;
};

struct Obj {
  uint8_t alive = 1;       // 0 dead, 1 alive, 2 either
  uint8_t dflt = 1;        // bits without a cell: 1 uninitialised, 2 zero, 4 anything
  bool summary = false;    // stands for several concrete objects
  i64 stride = 0;          // in bytes; > 0: cells describe every element at once
  IntVal size;
  i64 prefix = 0;          // this many leading bytes are initialised for certain
  bool lowered = false;    // uninitialised bytes may have been copied in since it was created
  i64 nulMax = -1;         // >= 0: a NUL byte exists at some offset in [0, nulMax] and all bytes before it are initialised
  std::vector<Cell> cells;

  Val read(i64 off, int w, Type* ty, int bfW) const;
  void write(i64 off, int w, Type* ty, const Val& v);       // strong
  void weak(i64 off, int w, Type* ty, int bfW, const Val& v);
  void explode(i64 off, i64 w);                             // forget structure, keep "initialised or not"
  bool leq(const Obj& b) const;
};
using ObjP = std::shared_ptr<const Obj>;
ObjP joinObj(const ObjP& a, const ObjP& b, const std::vector<i128>* thr);  // thr: widen

struct Sym { int var; const IExpr* e; };

constexpr int CHUNK = 16;
using Chunk = std::array<ObjP, CHUNK>;

struct State {
  bool bot = true;
  bool must = false;   // every execution reaches this state
  std::vector<std::shared_ptr<const Chunk>> mem;
  std::shared_ptr<const Octagon> oct;
  std::shared_ptr<const Poly> poly;
  std::vector<Sym> sym;
  std::vector<std::pair<int, int>> guards;  // (variable, heap base): the object exists only if the variable is not NULL

  ObjP get(int base) const {
    size_t c = (size_t)base / CHUNK;
    return c < mem.size() && mem[c] ? (*mem[c])[(size_t)base % CHUNK] : nullptr;
  }
  void set(int base, ObjP o);
  Obj& edit(int base);  // a private copy, valid until the next set or edit
  void kill() { bot = true; mem.clear(); oct.reset(); poly.reset(); sym.clear(); guards.clear(); }
  bool leq(const State& b) const;
  State join(const State& b) const;
  State widen(const State& b, const std::vector<i128>& thr, bool dropRel) const;
  void dropSym(int var, const std::function<bool(const IExpr*, int)>& uses);
};

}  // namespace ws
