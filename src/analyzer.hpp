// The abstract interpreter: transfer functions, checks and the fixpoint engine.
#pragma once
#include <functional>
#include "alarm.hpp"
#include "state.hpp"

namespace ws {

struct Options {
  int unroll = 2;            // loop iterations kept apart before widening
  int widenDelay = 3;
  int narrow = 2;
  int maxContexts = 4000;
  int cacheSize = 3;
  bool thresholds = true, octagons = true, polyhedra = true, symbolic = true, partition = true;
  bool mallocMayFail = true, leaks = true;
  std::string entry = "main";
};

struct Alarm {
  AK kind;
  Loc loc;
  int id = 0;
  bool definite = false, witnessed = false;
  std::string detail;
  std::vector<std::string> path;
  std::vector<std::string> facts;
  int fn = -1, block = -1;
  const IExpr* cond = nullptr;      // expression whose value shows the error
  std::vector<std::string> precond;
  std::vector<std::pair<Loc, IntVal>> inputNeed;  // necessary ranges of nondeterministic inputs
  bool spurious = false;            // the backward pass found no failing run
  std::vector<i128> witness;
};

struct Rec { int block; State st; };

struct PackVar { int var = -1, base = -1, kind = 0; i64 unit = 1; };  // kind 0: variable, 1: prefix ghost, 2: size ghost
struct FuncInfo {
  std::vector<PackVar> pack;
  std::vector<int> polyVars;
  std::vector<int> flagVars;
  std::map<int, int> octOf, polyOf, prefOf, sizeOf;
  // weak topological order: a flat list with nested components
  struct Elem { int block; bool isComp; std::vector<Elem> body; };
  std::vector<Elem> wto;
  std::vector<bool> inLoop;
};

struct Lin {
  std::vector<std::pair<int, i128>> t;  // variable, coefficient
  i128 lo = 0, hi = 0;
  bool exact() const { return lo == hi; }
};

struct CallResult { State entry, exit; std::vector<Rec> recs; std::vector<int> endless; bool checked = false; };
struct Context {
  int fn = -1, parent = -1, site = 0;
  std::vector<CallResult> cache;
  std::map<std::pair<int, int>, int> child;  // (call site, callee) -> context
};
struct RecSummary { bool active = false, changed = false; int grown = 0; State entry, exit; };

struct Abs {
  const Program& P;
  Options opt;
  int nv, nf;
  std::vector<FuncInfo> info;
  std::map<int, int> siteBase;             // allocation instruction -> recent base (old = +1)
  std::map<int, i64> siteElem;
  std::vector<int> baseSite;               // for heap bases
  std::vector<Loc> siteLoc;
  std::vector<i128> thr, thrFew;       // widening thresholds; the second list is used once the first has been slow
  std::vector<Context> ctxs;
  std::vector<RecSummary> rsum;
  std::vector<int> summaryCtx;
  std::map<std::pair<int, int>, std::vector<State>> inv;  // (function, block) -> recorded states
  struct CheckRec { Loc loc; int status = 0; };           // bit 0: seen safe, bit 1: alarm
  std::map<std::pair<int, int>, CheckRec> checks;         // (node, kind)
  std::map<std::pair<int, int>, Alarm> alarms;
  bool check = false;
  int quiet = 0;
  int curFn = -1, curBlock = -1;
  const IExpr* curCond = nullptr;
  std::vector<std::pair<int, Loc>> stack;  // calls in progress
  size_t transfers = 0, iterations = 0;
  State finalState;
  std::vector<std::string> notes;

  explicit Abs(const Program& p, const Options& o = {});
  void run();
  int deadBase() const { return nv + nf + (int)baseSite.size(); }  // target of pointers to ended variables
  std::string baseName(int b) const;
  std::function<std::string(int)> namer() const { return [this](int b) { return baseName(b); }; }

  // --- evaluation
  Val eval(const IExpr* e, State& s);
  Val evalQ(const IExpr* e, const State& s);
  Val evalBin(const IExpr* e, State& s);
  Val castVal(const IExpr* e, Val a, State& s);
  void chk(AK k, int id, Loc l, int verdict, State& s, const std::string& detail);
  struct Acc { std::vector<Tgt> t; bool any = false; };
  Acc access(const IExpr* addr, const Val& a, i64 size, int align, bool write, int id, Loc l, State& s);
  Val loadFrom(const Acc& a, const IExpr* addr, Type* ty, int bfOff, int bfW, const State& s);
  Val load(const IExpr* addr, Type* ty, int bfOff, int bfW, int id, Loc l, State& s);
  void storeTo(const Acc& a, const IExpr* addr, Type* ty, int bfOff, int bfW, const Val& v, State& s);
  bool offsetsOf(const Obj& o, const IntVal& off, i64 size, std::vector<i64>& out, bool& strong) const;
  void havocObj(int base, State& s, bool undef);
  void havocAll(State& s);
  void weakRegion(int base, i64 lo, i64 hi, State& s);

  // --- relations
  Lin lin(const IExpr* e, const State& s);
  Lin linUp(const IExpr* e, const State& s);
  static Lin linSub(const Lin& a, const Lin& b);
  void linRange(const Lin& l, const State& s, i128& lo, i128& hi);  // bounds of a linear form
  bool inLin = false;
  void flushGhosts(State& s);
  void lowerPrefix(int base, i128 bytes, State& s);  // bytes from here on may have become uninitialised
  bool linVar(int v) const { return P.isReg(v) && P.var(v).ty->isInt(); }
  void assignRel(int var, const Lin* L, const Val& v, State& s);
  void forgetRel(int var, State& s);
  void addLin(Lin l, State& s);             // l <= 0
  void reduceRel(State& s);
  void syncRange(int var, State& s);
  IntVal rangeOf(int var, const State& s);
  bool ghostIndex(const IExpr* addr, int base, i64 unit, const State& s, Lin& l);
  bool proveLess(const Lin& l, int octIdx, i128 slack, const State& s);  // l + slack <= ghost
  void refine(const IExpr* e, const Val& v, State& s);
  void assume(const IExpr* e, bool truth, State& s, int depth = 0);
  void assumeCmp(Op op, const IExpr* a, const IExpr* b, State& s);
  static bool uses(const IExpr* e, int var);

  // --- statements
  void exec(const Instr& i, State& s);
  void callInstr(const Instr& i, State& s);
  void builtin(const Func& f, const Instr& i, std::vector<Val>& a, State& s);
  void setReg(int var, const Val& v, const IExpr* e, State& s);
  void beginVar(int var, State& s);
  void endBase(int b, State& s);
  Obj freshObj(int var) const;
  void copyObj(const Acc& d, const Acc& src, i64 size, Type* ty, State& s);
  int allocHeap(int site, const IntVal& size, uint8_t dflt, const IExpr* sizeE, State& s);
  void renameBase(int from, int to, State& s);
  void dropGuards(int var, int base, State& s);
  void guardNull(int var, State& s);
  void freePtr(const Val& v, int id, Loc l, State& s);
  IntVal strLen(const IExpr* e, const Val& v, int id, Loc l, State& s, bool bounded = false);
  bool isStackLocal(int base) const { return base < nv && !P.var(base).global; }

  // --- engine
  State callFunction(int f, State s, const std::vector<Val>& args, int site, Loc l);
  State runBody(int f, const State& entry, std::vector<Rec>& recs, std::vector<int>& endless);
  void checkBody(int f, const std::vector<Rec>& recs, const std::vector<int>& endless);
  size_t exits = 0;
  int curCtx = -1;
  Val retVal;
  void prepareFrame(int f, State& s);
  void buildInfo(int f);
  void seedGlobals(State& s);
};

}  // namespace ws
