// Concrete interpreter of the IR with byte-accurate memory and full error checking.
#pragma once
#include <functional>
#include "alarm.hpp"
#include "ir.hpp"

namespace ws {

struct RtError {
  AK kind;
  Loc loc;
  std::string detail;
};

struct CVal {
  bool isF = false;
  i128 i = 0;
  double f = 0;
};

struct InputUse { Loc loc; i128 lo, hi; i128 value; };

struct CObj {
  std::vector<uint8_t> bytes, init;
  i64 size = 0;
  bool alive = true, heap = false, readOnly = false;
  int var = -1, fn = -1;
  int site = -1;  // allocation instruction id
};

enum class RunEnd { Returned, Exited, Aborted, Error, StepLimit, AssumeFailed, Unsupported };

struct Halt { RunEnd end; };

struct Interp {
  const Program& P;
  std::vector<i128> inputs;
  std::vector<int> mallocFails;   // indices of allocations that return NULL
  size_t maxSteps = 200000;
  std::function<void(int fn, int block)> onBlock;

  std::vector<CObj> objs;
  std::vector<int> varObj;        // variable id -> object of its current activation
  std::vector<InputUse> used;
  std::vector<std::pair<int, int>> trace;
  bool keepTrace = false;
  std::string out;
  RtError err{AK::Count, {}, ""};
  std::map<int, int> lastAlloc;   // allocation instruction -> object of its latest attempt, -1 if that failed
  size_t steps = 0, allocs = 0;
  int depth = 0;
  i128 exitCode = 0;
  std::map<i128, u64> seenConst;  // comparison operands, used to guide the search

  explicit Interp(const Program& p) : P(p) {}
  RunEnd run();

  static u64 enc(int obj, i64 off) { return ((u64)(obj + 1) << 32) | (uint32_t)(int32_t)off; }
  static int pobj(u64 p) { return (int)(p >> 32) - 1; }
  static i64 poff(u64 p) { return (int32_t)(uint32_t)p; }
  CVal eval(const IExpr* e);
  bool readScalar(int obj, i64 off, Type* ty, int bfOff, int bfW, CVal& out) const;  // no checks beyond initialisation

 private:
  size_t nextInput = 0, inputCount = 0;
  [[noreturn]] void error(AK k, Loc l, const std::string& d = "");
  int alloc(i64 size, int var);
  int function(int f, const std::vector<CVal>& args, Loc l);
  void exec(const Instr& i);
  CVal builtin(const Func& f, const Instr& i, std::vector<CVal>& a);
  std::pair<int, i64> access(u64 p, i64 size, int align, Loc l, bool write);
  CVal loadAt(u64 p, Type* ty, int bfOff, int bfW, Loc l);
  void storeAt(u64 p, Type* ty, int bfOff, int bfW, const CVal& v, Loc l);
  CVal convert(const CVal& v, Type* from, Type* to, Loc l);
  i128 input(i128 lo, i128 hi, Loc l);
  std::string cstr(u64 p, Loc l);
  int byteAt(u64 p, i64 k, Loc l);
  void format(std::string& o, const std::vector<CVal>& a, const Instr& in, size_t at, Loc l);
};
i128 wrapInt(i128 v, const Type* ty);

}  // namespace ws
