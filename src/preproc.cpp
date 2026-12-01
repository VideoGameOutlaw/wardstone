// Preprocessor: object and function macros (hide sets, # and ##), conditionals,
// #include, #undef, #error, #line and #pragma (ignored).
#include <algorithm>
#include "ast.hpp"

namespace ws {

static const char* headerText(const std::string& n) {
  if (n == "stddef.h") return "#ifndef NULL\n#define NULL ((void*)0)\n#endif\ntypedef unsigned long size_t;typedef long ptrdiff_t;\n#define offsetof(t,m) ((size_t)&((t*)0)->m)\n";
  if (n == "stdint.h" || n == "inttypes.h")
    return "typedef signed char int8_t;typedef unsigned char uint8_t;typedef short int16_t;typedef unsigned short uint16_t;"
           "typedef int int32_t;typedef unsigned uint32_t;typedef long int64_t;typedef unsigned long uint64_t;"
           "typedef long intptr_t;typedef unsigned long uintptr_t;typedef unsigned long size_t;\n"
           "#define INT8_MIN (-128)\n#define INT8_MAX 127\n#define UINT8_MAX 255\n#define INT16_MIN (-32768)\n#define INT16_MAX 32767\n"
           "#define UINT16_MAX 65535\n#define INT32_MIN (-2147483647-1)\n#define INT32_MAX 2147483647\n#define UINT32_MAX 4294967295u\n"
           "#define INT64_MAX 9223372036854775807L\n#define INT64_MIN (-9223372036854775807L-1)\n#define UINT64_MAX 18446744073709551615UL\n"
           "#define SIZE_MAX 18446744073709551615UL\n";
  if (n == "limits.h")
    return "#define CHAR_BIT 8\n#define SCHAR_MIN (-128)\n#define SCHAR_MAX 127\n#define UCHAR_MAX 255\n#define CHAR_MIN (-128)\n#define CHAR_MAX 127\n"
           "#define SHRT_MIN (-32768)\n#define SHRT_MAX 32767\n#define USHRT_MAX 65535\n#define INT_MIN (-2147483647-1)\n#define INT_MAX 2147483647\n"
           "#define UINT_MAX 4294967295u\n#define LONG_MAX 9223372036854775807L\n#define LONG_MIN (-9223372036854775807L-1)\n"
           "#define ULONG_MAX 18446744073709551615UL\n#define LLONG_MAX LONG_MAX\n#define LLONG_MIN LONG_MIN\n#define ULLONG_MAX ULONG_MAX\n";
  if (n == "float.h") return "#define FLT_MAX 3.40282346638528859812e+38f\n#define DBL_MAX 1.79769313486231570815e+308\n#define DBL_EPSILON 2.2204460492503131e-16\n#define FLT_EPSILON 1.1920928955078125e-07f\n#define DBL_MIN 2.2250738585072014e-308\n";
  if (n == "stdbool.h") return "#define bool _Bool\n#define true 1\n#define false 0\n";
  if (n == "assert.h") return "#undef assert\n#ifdef NDEBUG\n#define assert(e) ((void)0)\n#else\n#define assert(e) __wardstone_check((e)!=0)\n#endif\n";
  if (n == "stdlib.h")
    return "typedef unsigned long size_t;\n#ifndef NULL\n#define NULL ((void*)0)\n#endif\n#define EXIT_SUCCESS 0\n#define EXIT_FAILURE 1\n#define RAND_MAX 2147483647\n"
           "void*malloc(size_t);void*calloc(size_t,size_t);void*realloc(void*,size_t);void free(void*);void exit(int);void abort(void);"
           "int abs(int);long labs(long);int atoi(const char*);int rand(void);void srand(unsigned);char*getenv(const char*);int system(const char*);\n";
  if (n == "string.h")
    return "typedef unsigned long size_t;\n#ifndef NULL\n#define NULL ((void*)0)\n#endif\n"
           "void*memcpy(void*,const void*,size_t);void*memmove(void*,const void*,size_t);void*memset(void*,int,size_t);int memcmp(const void*,const void*,size_t);"
           "size_t strlen(const char*);char*strcpy(char*,const char*);char*strncpy(char*,const char*,size_t);char*strcat(char*,const char*);"
           "int strcmp(const char*,const char*);int strncmp(const char*,const char*,size_t);char*strchr(const char*,int);\n";
  if (n == "stdio.h")
    return "typedef unsigned long size_t;\n#ifndef NULL\n#define NULL ((void*)0)\n#endif\n#define EOF (-1)\n"
           "typedef struct __ws_file{int fd;}FILE;extern FILE*stdin;extern FILE*stdout;extern FILE*stderr;"
           "int printf(const char*,...);int fprintf(FILE*,const char*,...);int snprintf(char*,size_t,const char*,...);int puts(const char*);int putchar(int);int getchar(void);"
           "char*fgets(char*,int,FILE*);\n";
  if (n == "math.h")
    return "double sqrt(double);double fabs(double);double floor(double);double ceil(double);double sin(double);double cos(double);double exp(double);double log(double);"
           "float sqrtf(float);float fabsf(float);\n#define NAN (0.0/0.0)\n";
  if (n == "ctype.h") return "int isdigit(int);int isalpha(int);int isspace(int);int isupper(int);int islower(int);int toupper(int);int tolower(int);int isalnum(int);\n";
  if (n == "wardstone.h") return "\n";
  return nullptr;
}

namespace {
struct Macro {
  bool fn = false, variadic = false;
  std::vector<std::string> params;
  std::vector<Token> body;
};

struct PP {
  Unit& u;
  const FrontOptions& o;
  std::map<std::string, Macro> macros;
  std::set<std::string> guards;
  std::vector<Token> out;
  int depth = 0;
  size_t budget = 4000000;

  void lines(const std::string& text, int file, const std::string& dir) {
    if (++depth > 40) throw CompileError(Loc{file, 1, 1}, "#include nested too deeply");
    std::vector<Token> toks = lexFile(u, text, file);
    struct Cond { bool active, taken, sawElse; };
    std::vector<Cond> st;
    std::vector<Token> pending;
    size_t i = 0;
    auto active = [&] { for (auto& c : st) if (!c.active) return false; return true; };
    auto flush = [&] { expandAll(pending, out); pending.clear(); };
    while (i < toks.size()) {
      Token& t = toks[i];
      if (t.bol && t.k == T::Punct && t.s == "#") {
        size_t e = i + 1;
        while (e < toks.size() && !toks[e].bol) e++;
        std::vector<Token> ln(toks.begin() + i + 1, toks.begin() + e);
        ln.erase(std::remove_if(ln.begin(), ln.end(), [](const Token& x) { return x.k == T::Annot; }), ln.end());
        Loc loc = t.loc;
        i = e;
        flush();
        if (ln.empty()) continue;
        std::string d = ln[0].s;
        ln.erase(ln.begin());
        if (d == "ifdef" || d == "ifndef") {
          if (active() && (ln.empty() || ln[0].k != T::Ident)) throw CompileError(loc, "#" + d + " needs a name");
          bool v = !ln.empty() && macros.count(ln[0].s) == (d == "ifdef" ? 1u : 0u);
          st.push_back({v, v, false});
        } else if (d == "if") {
          bool v = active() ? evalIf(ln, loc) : true;
          st.push_back({v, v, false});
        } else if (d == "elif") {
          if (st.empty() || st.back().sawElse) throw CompileError(loc, "#elif without #if");
          Cond c = st.back();
          st.pop_back();
          bool v = !c.taken && active() && evalIf(ln, loc);
          st.push_back({v, c.taken || v, false});
        } else if (d == "else") {
          if (st.empty() || st.back().sawElse) throw CompileError(loc, "#else without #if");
          st.back().active = !st.back().taken;
          st.back().taken = st.back().sawElse = true;
        } else if (d == "endif") {
          if (st.empty()) throw CompileError(loc, "#endif without #if");
          st.pop_back();
        } else if (!active()) {
        } else if (d == "define") {
          define(ln, loc);
        } else if (d == "undef") {
          if (ln.empty() || ln[0].k != T::Ident) throw CompileError(loc, "#undef needs a name");
          macros.erase(ln[0].s);
        } else if (d == "include") {
          include(ln, loc, dir);
        } else if (d == "error") {
          std::string m;
          for (auto& x : ln) m += " " + x.s;
          throw CompileError(loc, "#error" + m);
        } else if (d != "pragma" && d != "line" && d != "warning") {
          throw CompileError(loc, "unknown directive #" + d);
        }
        continue;
      }
      if (active()) pending.push_back(t);
      i++;
    }
    if (!st.empty()) throw CompileError(Loc{file, 1, 1}, "unterminated #if");
    flush();
    depth--;
  }

  void define(std::vector<Token>& ln, Loc loc) {
    if (ln.empty() || ln[0].k != T::Ident || ln[0].s == "defined") throw CompileError(loc, "#define needs a name");
    Macro m;
    size_t i = 1;
    if (ln.size() > 1 && ln[1].s == "(" && ln[1].k == T::Punct && !ln[1].space) {
      m.fn = true;
      i = 2;
      while (i < ln.size() && ln[i].s != ")") {
        if (ln[i].s == "...") { m.variadic = true; m.params.push_back("__VA_ARGS__"); i++; }
        else if (ln[i].k == T::Ident) m.params.push_back(ln[i++].s);
        else throw CompileError(loc, "bad macro parameter list");
        if (i < ln.size() && ln[i].s == ",") { if (m.variadic) throw CompileError(loc, "bad macro parameter list"); i++; }
        else if (i < ln.size() && ln[i].s != ")") throw CompileError(loc, "bad macro parameter list");
      }
      if (i >= ln.size()) throw CompileError(loc, "unterminated macro parameter list");
      i++;
    }
    m.body.assign(ln.begin() + i, ln.end());
    if (!m.body.empty() && (m.body.front().s == "##" || m.body.back().s == "##") ) throw CompileError(loc, "## at the edge of a macro");
    macros[ln[0].s] = m;
  }

  void include(std::vector<Token> ln, Loc loc, const std::string& dir) {
    if (!ln.empty() && ln[0].k == T::Ident) { std::vector<Token> x; expandAll(ln, x); ln = x; }
    if (ln.empty()) throw CompileError(loc, "#include needs a file");
    if (ln[0].k == T::Str) {
      std::vector<std::string> dirs{dir};
      dirs.insert(dirs.end(), o.includeDirs.begin(), o.includeDirs.end());
      for (auto& d : dirs) {
        bool ok;
        std::string p = d.empty() ? ln[0].s : d + "/" + ln[0].s;
        std::string text = readFile(p, ok);
        if (!ok) continue;
        u.files.push_back(p);
        u.fileText.push_back(text);
        size_t sl = p.rfind('/');
        lines(text, (int)u.files.size() - 1, sl == std::string::npos ? "" : p.substr(0, sl));
        return;
      }
      throw CompileError(loc, "cannot find \"" + ln[0].s + "\"");
    }
    std::string n;
    for (size_t i = 1; i < ln.size() && ln[i].s != ">"; i++) n += ln[i].s;
    const char* h = ln[0].s == "<" ? headerText(n) : nullptr;
    if (!h) throw CompileError(loc, "no model of header <" + n + ">");
    if (n != "assert.h" && !guards.insert(n).second) return;
    u.files.push_back("<" + n + ">");
    u.fileText.push_back(h);
    lines(h, (int)u.files.size() - 1, "");
  }

  // Dave Prosser's algorithm on a worklist.
  void expandAll(const std::vector<Token>& in, std::vector<Token>& res) {
    std::vector<Token> w(in.rbegin(), in.rend());
    while (!w.empty()) {
      if (budget-- == 0) throw CompileError(w.back().loc, "macro expansion is too large");
      Token t = w.back();
      w.pop_back();
      auto it = t.k == T::Ident ? macros.find(t.s) : macros.end();
      if (it == macros.end() || t.hide.count(t.s)) {
        if (t.k == T::Ident && t.s == "__LINE__") { t.k = T::Int; t.iv = t.loc.line; t.ty = u.types.Int; }
        else if (t.k == T::Ident && t.s == "__FILE__") { t.k = T::Str; t.s = u.files[t.loc.file]; }
        res.push_back(t);
        continue;
      }
      const Macro m = it->second;
      std::vector<std::vector<Token>> args;
      std::set<std::string> hs = t.hide;
      if (m.fn) {
        size_t p = w.size();
        if (p == 0 || w[p-1].s != "(" || w[p-1].k != T::Punct) { res.push_back(t); continue; }
        p--;
        int nest = 1;
        args.emplace_back();
        std::set<std::string> close;
        bool done = false;
        while (p > 0) {
          Token a = w[--p];
          if (a.k == T::Annot) continue;
          if (a.k == T::Punct) {
            if (a.s == "(") nest++;
            if (a.s == ")" && --nest == 0) { close = a.hide; done = true; break; }
            if (a.s == "," && nest == 1 && !(m.variadic && args.size() >= m.params.size())) { args.emplace_back(); continue; }
          }
          args.back().push_back(a);
        }
        if (!done) throw CompileError(t.loc, "unterminated macro call '" + t.s + "'");
        w.resize(p);
        if (m.params.empty() && args.size() == 1 && args[0].empty()) args.clear();
        if (m.variadic && args.size() + 1 == m.params.size()) args.emplace_back();
        if (args.size() != m.params.size()) throw CompileError(t.loc, "macro '" + t.s + "' takes " + std::to_string(m.params.size()) + " arguments");
        std::set<std::string> is;
        std::set_intersection(hs.begin(), hs.end(), close.begin(), close.end(), std::inserter(is, is.begin()));
        hs = is;
      }
      hs.insert(t.s);
      std::vector<Token> b = subst(m, args, t);
      for (auto& x : b) { x.hide.insert(hs.begin(), hs.end()); x.loc = t.loc; }
      w.insert(w.end(), b.rbegin(), b.rend());
    }
  }

  static std::string spell(const Token& t) {
    if (t.k == T::Str) {
      std::string r = "\"";
      for (char c : t.s) { if (c == '"' || c == '\\') r += '\\'; if (c == '\n') r += "\\n"; else r += c; }
      return r + "\"";
    }
    if (t.k == T::Int && t.s == "'") return "'" + std::string(1, (char)t.iv) + "'";
    return t.s;
  }

  std::vector<Token> subst(const Macro& m, const std::vector<std::vector<Token>>& args, const Token& at) {
    std::vector<Token> r;
    auto param = [&](const Token& t) -> int {
      if (t.k != T::Ident) return -1;
      for (size_t i = 0; i < m.params.size(); i++) if (m.params[i] == t.s) return (int)i;
      return -1;
    };
    const auto& b = m.body;
    for (size_t i = 0; i < b.size(); i++) {
      if (m.fn && b[i].s == "#" && b[i].k == T::Punct) {
        int p = i + 1 < b.size() ? param(b[i+1]) : -1;
        if (p < 0) throw CompileError(at.loc, "# must be followed by a parameter");
        Token t;
        t.k = T::Str;
        for (size_t k = 0; k < args[p].size(); k++) t.s += (k && args[p][k].space ? " " : "") + spell(args[p][k]);
        t.loc = at.loc;
        r.push_back(t);
        i++;
        continue;
      }
      if (b[i].s == "##" && b[i].k == T::Punct && i + 1 < b.size()) {
        std::vector<Token> rhs;
        int p = param(b[i+1]);
        if (p >= 0) rhs = args[p]; else rhs = {b[i+1]};
        i++;
        if (rhs.empty()) continue;
        if (r.empty()) { r = rhs; continue; }
        Token l = r.back();
        r.pop_back();
        std::vector<Token> joined = lexFile(u, spell(l) + spell(rhs[0]), at.loc.file);
        if (joined.size() != 1) throw CompileError(at.loc, "## does not form one token");
        joined[0].hide = l.hide;
        joined[0].bol = false;
        r.push_back(joined[0]);
        r.insert(r.end(), rhs.begin() + 1, rhs.end());
        continue;
      }
      int p = param(b[i]);
      if (p < 0) { r.push_back(b[i]); continue; }
      if (i + 1 < b.size() && b[i+1].s == "##" && b[i+1].k == T::Punct) {
        if (args[p].empty()) {  // placemarker
          i += 2;
          if (i < b.size()) { int q = param(b[i]); if (q >= 0) r.insert(r.end(), args[q].begin(), args[q].end()); else r.push_back(b[i]); }
          continue;
        }
        r.insert(r.end(), args[p].begin(), args[p].end());
        continue;
      }
      expandAll(args[p], r);
    }
    for (auto& t : r) t.bol = false;
    return r;
  }

  // #if expressions
  std::vector<Token> ex;
  size_t ep = 0;
  Loc eloc;
  int edepth = 0;
  bool evalIf(const std::vector<Token>& ln, Loc loc) {
    std::vector<Token> a, b;
    for (size_t i = 0; i < ln.size(); i++) {
      if (ln[i].k == T::Ident && ln[i].s == "defined") {
        bool par = i + 1 < ln.size() && ln[i+1].s == "(";
        size_t q = i + (par ? 2 : 1);
        if (q >= ln.size() || ln[q].k != T::Ident || (par && (q + 1 >= ln.size() || ln[q+1].s != ")"))) throw CompileError(loc, "bad use of defined");
        Token t;
        t.k = T::Int;
        t.iv = macros.count(ln[q].s) ? 1 : 0;
        t.loc = loc;
        a.push_back(t);
        i = par ? q + 1 : q;
      } else a.push_back(ln[i]);
    }
    expandAll(a, b);
    ex = b;
    ep = 0;
    eloc = loc;
    edepth = 0;
    i128 v = ternary();
    if (ep != ex.size()) throw CompileError(loc, "bad #if expression");
    return v != 0;
  }
  std::string peek() const { return ep < ex.size() && ex[ep].k == T::Punct ? ex[ep].s : ""; }
  i128 prim() {
    if (++edepth > 200) throw CompileError(eloc, "#if expression nested too deeply");
    i128 r = 0;
    if (ep >= ex.size()) throw CompileError(eloc, "bad #if expression");
    Token t = ex[ep++];
    if (t.k == T::Int) r = t.iv;
    else if (t.k == T::Ident) r = 0;
    else if (t.s == "(") { r = ternary(); if (peek() != ")") throw CompileError(eloc, "expected ) in #if"); ep++; }
    else if (t.s == "!") r = !prim();
    else if (t.s == "-") r = -prim();
    else if (t.s == "+") r = prim();
    else if (t.s == "~") r = ~prim();
    else throw CompileError(eloc, "bad #if expression");
    edepth--;
    return (i128)(i64)r;
  }
  i128 bin(int prec) {
    static const std::vector<std::vector<std::string>> lv = {{"||"}, {"&&"}, {"|"}, {"^"}, {"&"}, {"==", "!="}, {"<", ">", "<=", ">="}, {"<<", ">>"}, {"+", "-"}, {"*", "/", "%"}};
    if (prec == (int)lv.size()) return prim();
    i128 a = bin(prec + 1);
    while (std::find(lv[prec].begin(), lv[prec].end(), peek()) != lv[prec].end()) {
      std::string p = peek();
      ep++;
      i128 b = bin(prec + 1);
      if ((p == "/" || p == "%") && b == 0) throw CompileError(eloc, "division by zero in #if");
      if (p == "||") a = a || b; else if (p == "&&") a = a && b; else if (p == "|") a |= b; else if (p == "^") a ^= b; else if (p == "&") a &= b;
      else if (p == "==") a = a == b; else if (p == "!=") a = a != b; else if (p == "<") a = a < b; else if (p == ">") a = a > b;
      else if (p == "<=") a = a <= b; else if (p == ">=") a = a >= b; else if (p == "<<") a = (i64)((u64)a << (b & 63)); else if (p == ">>") a >>= (int)(b & 63);
      else if (p == "+") a += b; else if (p == "-") a -= b; else if (p == "*") a *= b; else if (p == "/") a /= b; else a %= b;
      a = (i128)(i64)a;
    }
    return a;
  }
  i128 ternary() {
    i128 c = bin(0);
    if (peek() != "?") return c;
    ep++;
    i128 a = ternary();
    if (peek() != ":") throw CompileError(eloc, "expected : in #if");
    ep++;
    i128 b = ternary();
    return c ? a : b;
  }
};
}  // namespace

std::vector<Token> preprocess(Unit& u, const std::string& path, const std::string& text, const FrontOptions& o) {
  u.files.push_back(path);
  u.fileText.push_back(text);
  PP pp{u, o, {}, {}, {}, 0, 4000000, {}, 0, {}, 0};
  auto def = [&](const std::string& n, const std::string& v) {
    std::vector<Token> b = lexFile(u, v, 0);
    Macro m;
    m.body = b;
    pp.macros[n] = m;
  };
  def("__WARDSTONE__", "1");
  def("__STDC__", "1");
  def("__STDC_VERSION__", "201112L");
  for (auto& d : o.defines) def(d.first, d.second);
  size_t sl = path.rfind('/');
  pp.lines(text, 0, sl == std::string::npos ? "" : path.substr(0, sl));
  Token e;
  e.loc = pp.out.empty() ? Loc{0, 1, 1} : pp.out.back().loc;
  // adjacent string literals
  std::vector<Token> r;
  for (auto& t : pp.out) {
    if (t.k == T::Str && !r.empty() && r.back().k == T::Str) r.back().s += t.s;
    else r.push_back(t);
  }
  r.push_back(e);
  return r;
}

}  // namespace ws
