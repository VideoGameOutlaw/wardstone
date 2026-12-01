#include "fuzzgen.hpp"

namespace ws {

namespace {
struct V { std::string name, type; int arr = 0; bool ro = false; };

// Joins strings left to right. The operands of `+` may be evaluated in either order, those of `<<` may not (C++17), and
// they draw random numbers: the same seed must give the same program with every compiler.
std::string operator<<(const std::string& a, const std::string& b) { return a + b; }

struct Gen {
  Rng r;
  GenOptions o;
  std::string out;
  int ind = 0, uid = 0, loops = 0;
  std::vector<V> globals;
  std::vector<std::vector<V>> scopes;
  struct Fn { std::string name; int args; bool ptr; };
  std::vector<Fn> fns;
  bool inRec = false;

  Gen(u64 seed, const GenOptions& op) : r(seed), o(op) {}
  void line(const std::string& s) { out += std::string((size_t)ind * 2, ' ') << s << "\n"; }
  std::string nm(const char* p) { return o.prefix + p + std::to_string(uid++); }
  std::string itype() {
    static const char* t[] = {"int", "int", "int", "int", "unsigned", "short", "unsigned char", "signed char", "long", "unsigned long", "unsigned short"};
    return t[r.below(11)];
  }
  std::vector<V> pick(bool scalar) {
    std::vector<V> c;
    for (auto& s : scopes) for (auto& v : s) if ((v.arr == 0) == scalar && v.type != "ptr" && v.type != "S" && v.type != "U" && v.type != "double" && v.type != "float" && v.type != "char*") c.push_back(v);
    for (auto& v : globals) if ((v.arr == 0) == scalar && v.type != "S") c.push_back(v);
    return c;
  }
  std::vector<V> ofType(const std::string& t) {
    std::vector<V> c;
    for (auto& s : scopes) for (auto& v : s) if (v.type == t) c.push_back(v);
    for (auto& v : globals) if (v.type == t && v.arr == 0) c.push_back(v);
    return c;
  }
  template <class X> const X& any(const std::vector<X>& v) { return v[(size_t)r.below((int)v.size())]; }

  std::string konst() {
    switch (r.below(8)) {
      case 0: return std::to_string(r.below(3));
      case 1: return std::to_string(r.below(200) - 100);
      case 2: return r.chance(50) ? "2147483647" : "255";
      case 3: return "0x" << std::to_string(1 + r.below(9)) << "fu";
      default: return std::to_string(r.below(20) - 5);
    }
  }
  std::string index(int n, int d) {
    if (r.chance(o.risk)) return expr(d - 1);
    if (r.chance(40)) return std::to_string(r.below(n));
    return "(unsigned)(" << expr(d - 1) << ") % " << std::to_string(n) << "u";
  }
  std::string lvalue(int d) {
    auto s = pick(true);
    auto a = pick(false);
    auto p = ofType("ptr");
    auto st = ofType("S");
    for (int k = 0; k < 4; k++) {
      int c = r.below(10);
      if (c < 5 && !s.empty()) { const V& v = any(s); if (!v.ro) return v.name; }
      else if (c < 8 && !a.empty()) { const V& v = any(a); return v.name << "[" << index(v.arr, d) << "]"; }
      else if (c == 8 && !p.empty() && d > 0) { std::string q = any(p).name; return "*" << q; }
      else if (!st.empty()) { static const char* f[] = {"a", "b", "c", "f1", "f2", "arr[1]", "in.x"}; return any(st).name << "." << f[r.below(7)]; }
    }
    return globals[0].name;
  }
  std::string expr(int d) {
    if (d <= 0 || r.chance(25)) {
      auto s = pick(true);
      if (s.empty() || r.chance(35)) return konst();
      return any(s).name;
    }
    switch (r.below(16)) {
      case 0: case 1: case 2: case 3: {
        static const char* op[] = {"+", "-", "*", "+", "-"};
        std::string a = expr(d - 1), b = expr(d - 1), p = op[r.below(5)];
        if (r.chance(o.risk * 3)) return "(" << a << " " << p << " " << b << ")";
        return "(int)((unsigned)(" << a << ") " << p << " (unsigned)(" << b << "))";
      }
      case 4: {
        std::string b = expr(d - 1);
        if (!r.chance(o.risk)) b = "((int)((" << b << ") & 15) + 1)";
        std::string a = expr(d - 1);
        if (!r.chance(o.risk)) a = "(int)(" << a << ")";
        return "(" << a << (r.chance(50) ? " / " : " % ") << "(" << b << "))";
      }
      case 5: {
        std::string b = r.chance(o.risk) ? expr(d - 1) : "((" << expr(d - 1) << ") & 7)";
        if (r.chance(50)) return "((unsigned)(" << expr(d - 1) << ") << (" << b << "))";
        return "((" << expr(d - 1) << ") >> (" << b << "))";
      }
      case 6: case 7: { static const char* op[] = {"&", "|", "^"}; return "((" << expr(d - 1) << ") " << op[r.below(3)] << " (" << expr(d - 1) << "))"; }
      case 8: { static const char* op[] = {"<", "<=", ">", ">=", "==", "!="}; return "(" << expr(d - 1) << " " << op[r.below(6)] << " " << expr(d - 1) << ")"; }
      case 9: return "(" << cond(d - 1) << " ? " << expr(d - 1) << " : " << expr(d - 1) << ")";
      case 10: return "(" << itype() << ")(" << expr(d - 1) << ")";
      case 11: return r.chance(50) ? "~(" << expr(d - 1) << ")" : r.chance(50) ? "!(" << expr(d - 1) << ")" : "(int)(-(unsigned)(" << expr(d - 1) << "))";
      case 12: { auto a = pick(false); if (!a.empty()) { const V& v = any(a); return v.name << "[" << index(v.arr, d) << "]"; } return konst(); }
      case 13: { auto p = ofType("ptr"); if (!p.empty()) return "*" << any(p).name; return konst(); }
      case 14: { auto st = ofType("S"); if (!st.empty()) { static const char* f[] = {"a", "b", "c", "f1", "f2", "arr[0]", "in.y"}; return any(st).name << "." << f[r.below(7)]; } return konst(); }
      default: { auto f = ofType("double"); if (!f.empty() && !o.forClang) { if (r.chance(60)) return "(" << any(f).name << " < " << any(f).name << ")"; if (r.chance(20)) return "(int)" << any(f).name; } return konst(); }
    }
  }
  std::string cond(int d) {
    switch (r.below(6)) {
      case 0: return "(" << cond1(d) << " && " << cond1(d) << ")";
      case 1: return "(" << cond1(d) << " || " << cond1(d) << ")";
      default: return cond1(d);
    }
  }
  std::string cond1(int d) {
    static const char* op[] = {"<", "<=", ">", ">=", "==", "!="};
    return "(" << expr(d - 1) << " " << op[r.below(6)] << " " << expr(d - 1) << ")";
  }
  std::string fexpr(int d) {
    auto f = ofType("double");
    if (d <= 0 || f.empty() || r.chance(25)) { if (!f.empty() && r.chance(60)) return any(f).name; return std::to_string(r.below(40) - 20) + (r.chance(50) ? ".5" : ".0"); }
    static const char* op[] = {"+", "-", "*"};
    if (r.chance(10)) return "(" << fexpr(d - 1) << " / (" << fexpr(d - 1) << "))";
    if (r.chance(10)) return "(double)(float)" << fexpr(d - 1);
    if (r.chance(12)) return "(double)(" << expr(1) << ")";
    return "(" << fexpr(d - 1) << " " << op[r.below(3)] << " " << fexpr(d - 1) << ")";
  }

  void declScalar() {
    V v{nm("v"), itype(), 0, false};
    if (r.chance(o.risk)) line(v.type << " " << v.name << ";");
    else line(v.type << " " << v.name << " = " << expr(2) << ";");
    scopes.back().push_back(v);
  }
  void input() {
    V v{nm("in"), "int", 0, false};
    int lo = r.below(30) - 15;
    std::string hi = r.chance(85) ? std::to_string(lo + r.below(40)) : "2147483647";
    line("int " << v.name << " = __wardstone_int(" << std::to_string(lo) << ", " << hi << ");");
    scopes.back().push_back(v);
  }
  void declArray() {
    static const int sz[] = {2, 3, 4, 5, 8, 10, 80};
    V v{nm("a"), itype(), sz[r.below(7)], false};
    std::string n = std::to_string(v.arr);
    if (r.chance(45)) line(v.type << " " << v.name << "[" << n << "] = {" << konst() << ", " << konst() << "};");
    else {
      line(v.type << " " << v.name << "[" << n << "];");
      std::string i = nm("i");
      std::string lim = r.chance(o.risk) ? std::to_string(v.arr - 1) : n;
      line("for (int " << i << " = 0; " << i << " < " << lim << "; " << i << "++) " << v.name << "[" << i << "] = " << (r.chance(50) ? konst() : i) << ";");
    }
    scopes.back().push_back(v);
  }
  void declPtr() {
    V v{nm("p"), "ptr", 0, false};
    std::vector<V> t;
    for (auto& x : pick(true)) if (x.type == "int") t.push_back(x);
    std::vector<V> a;
    for (auto& x : pick(false)) if (x.type == "int") a.push_back(x);
    std::string init = "&" << globals[0].name;
    if (!t.empty() && r.chance(50)) init = "&" << any(t).name;
    else if (!a.empty()) { const V& q = any(a); init = r.chance(50) ? q.name : "&" << q.name << "[" << std::to_string(r.below(q.arr)) << "]"; }
    if (r.chance(o.risk)) init = "0";
    line("int *" << v.name << " = " << init << ";");
    scopes.back().push_back(v);
  }
  void body(int n, int d) {
    scopes.emplace_back();
    ind++;
    for (int k = 0; k < n; k++) stmt(d);
    ind--;
    scopes.pop_back();
  }
  void loop(int d) {
    loops++;
    std::string i = nm("i");
    int kind = r.below(6);
    auto ar = pick(false);
    int lim = 1 + r.below(12);
    if (kind == 5 && !ar.empty()) {
      const V a = any(ar);
      line("for (unsigned " << i << " = 0; " << i << " < " << std::to_string(a.arr) << "; " << i << "++) {");
      scopes.emplace_back();
      ind++;
      scopes.back().push_back({i, "unsigned", 0, true});
      line(a.name << "[" << i << "] = " << expr(2) << ";");
      if (d > 0 && r.chance(40)) stmt(d - 1);
      ind--;
      scopes.pop_back();
      line("}");
    } else if (kind < 3) {
      std::string bound = std::to_string(lim);
      auto s = pick(true);
      if (r.chance(40) && !s.empty()) bound = "(int)((" << any(s).name << ") & 15)";
      bool down = r.chance(20);
      if (down) line("for (int " << i << " = " << bound << "; " << i << " > 0; " << i << "--) {");
      else line("for (int " << i << " = " << std::to_string(r.below(3)) << "; " << i << " < " << bound << "; " << i << (r.chance(70) ? "++" : " += 2") << ") {");
      scopes.emplace_back();
      scopes.back().push_back({i, "int", 0, true});
      body(1 + r.below(3), d - 1);
      if (r.chance(30)) { ind++; line("if (" << cond1(2) << ") " << (r.chance(50) ? "break;" : "continue;")); ind--; }
      scopes.pop_back();
      line("}");
    } else if (kind == 3) {
      line("int " << i << " = " << std::to_string(lim) << ";");
      scopes.back().push_back({i, "int", 0, true});
      line("while (" << i << " > 0) {");
      body(1 + r.below(2), d - 1);
      ind++; line(i << "--;"); ind--;
      line("}");
    } else {
      line("int " << i << " = 0;");
      scopes.back().push_back({i, "int", 0, true});
      line("do {");
      body(1 + r.below(2), d - 1);
      ind++; line(i << "++;"); ind--;
      line("} while (" << i << " < " << std::to_string(lim) << " && " << cond1(2) << ");");
    }
    loops--;
  }
  // Larger shapes that the plain statement grammar would rarely produce.
  void idiom(int d) {
    std::string S = "struct " << o.prefix << "S", g = globals[0].name;
    std::string a = nm("z"), b = nm("z"), c = nm("z");
    switch (r.below(14)) {
      case 0: {  // pointer walk
        int n = 2 + r.below(5);
        line("int " << a << "[" << std::to_string(n) << "] = {" << konst() << "};");
        line("for (int *" << b << " = " << a << "; " << b << (r.chance(o.risk) ? " <= " : " < ") << a << " + " << std::to_string(n) << "; " << b << "++) *" << b << " = " << expr(1) << ";");
        line(g << " ^= " << a << "[" << index(n, 1) << "];");
        break;
      }
      case 1: {  // two dimensions
        line("int " << a << "[3][4] = {{1, 2}, {3}};");
        line(a << "[" << index(3, 1) << "][" << index(4, 1) << "] = " << expr(2) << ";");
        line(g << " ^= " << a << "[" << index(3, 1) << "][" << index(4, 1) << "];");
        break;
      }
      case 2: {  // array of structures
        line(S << " " << a << "[3] = {{1, 2, 3, 1, 1, {1, 2, 3}, {4, 5}}, {2}};");
        line(a << "[" << index(3, 1) << "].arr[" << index(3, 1) << "] = " << expr(1) << ";");
        line(a << "[" << index(3, 1) << "].f2 = " << expr(1) << ";");
        if (r.chance(50)) line(a << "[" << index(3, 1) << "] = " << a << "[" << index(3, 1) << "];");
        line(g << " ^= " << a << "[" << index(3, 1) << "].in.x + " << a << "[0].f2;");
        break;
      }
      case 3: {  // memcpy and memset of structures
        line(S << " " << a << " = {7, 2, 3, 1, -1, {1, 2, 3}, {4, 5}}, " << b << ";");
        if (r.chance(40)) line("memset(&" << a << ", 0, sizeof " << a << ");");
        line("memcpy(&" << b << ", &" << a << ", " << (r.chance(60) ? "sizeof " << b : std::to_string(4 * (1 + r.below(6)))) << ");");
        line(g << " ^= " << b << "." << (r.chance(60) ? "a" : "in.y") << ";");
        break;
      }
      case 4:  // stored pointer into an inner scope
        line("int *" << a << " = &" << g << ";");
        line("for (int " << b << " = 0; " << b << " < 2; " << b << "++) {");
        line("  int " << c << " = " << b << ";");
        line(r.chance(o.risk) ? "  *" << a << " ^= 1; " << a << " = &" << c << ";" : "  " << a << " = &" << c << "; *" << a << " += 1; " << a << " = &" << g << ";");
        line("}");
        break;
      case 5: {  // heap list
        if (!o.heap || loops) break;
        std::string L = "struct " << o.prefix << "L";
        line(L << " *" << a << " = 0;");
        line("for (int " << b << " = 0; " << b << " < " << std::to_string(1 + r.below(4)) << "; " << b << "++) {");
        line("  " << L << " *" << c << " = malloc(sizeof(" << L << "));");
        line("  if (" << c << ") { " << c << "->v = " << (r.chance(50) ? b : konst()) << "; " << c << "->next = " << a << "; " << a << " = " << c << "; }");
        line("}");
        line("while (" << a << ") { " << L << " *" << c << " = " << a << "->next; " << g << " ^= " << a << "->v; free(" << a << "); " << (r.chance(o.risk) ? "" : a << " = " << c << ";") << " }");
        break;
      }
      case 6: {  // calloc, realloc
        if (!o.heap || loops || o.forClang) break;
        line("int *" << a << " = calloc(4, sizeof(int));");
        line("if (" << a << ") {");
        line("  " << a << "[" << index(4, 1) << "] = " << expr(1) << ";");
        line("  int *" << b << " = realloc(" << a << ", 8 * sizeof(int));");
        line("  if (" << b << ") { " << g << " ^= " << b << "[" << std::to_string(r.chance(o.risk) ? 5 : 3) << "]; free(" << b << "); } else free(" << a << ");");
        line("}");
        break;
      }
      case 7: {  // function pointers
        std::vector<Fn> same;
        for (auto& f : fns) if (!f.ptr && f.args == 1) same.push_back(f);
        if (same.empty() || loops > 1) break;
        line("int (*" << a << ")(int) = " << any(same).name << ";");
        line("if (" << cond1(1) << ") " << a << " = " << (r.chance(o.risk) ? std::string("0") : any(same).name) << ";");
        line("int " << b << " = " << a << "(" << expr(1) << ");");
        line(g << " ^= " << b << ";");
        break;
      }
      case 11: {  // string functions on two buffers
        if (!o.strings || o.forClang || loops) break;
        int n = 8 + r.below(90);
        line("char " << a << "[" << std::to_string(n) << "], " << b << "[12];");
        line("strcpy(" << a << ", \"" << (r.chance(50) ? "ab" : "wardst") << "\");");
        if (r.chance(30)) line("memset(" << b << ", " << (r.chance(60) ? "0" : "65") << ", " << (r.chance(60) ? "12" : "7") << ");");
        else line("strncpy(" << b << ", " << a << ", " << std::to_string(2 + r.below(11)) << ");");
        int k = 1 + r.below(5);
        for (int q = 0; q < k; q++) {
          std::string x = r.chance(60) ? a : b, y = x == a ? b : a;
          switch (r.below(9)) {
            case 0: line(g << " ^= (int)strlen(" << x << ");"); break;
            case 1: line("strcpy(" << x << ", " << y << ");"); break;
            case 2: line("strcat(" << a << ", \"c\");"); break;
            case 3: line(x << "[" << index(12 < n ? 8 : n, 1) << "] = " << (r.chance(60) ? "0" : "'q'") << ";"); break;
            case 4: line(g << " ^= strncmp(" << a << ", " << b << ", " << std::to_string(r.below(9)) << ") < 0;"); break;
            case 5: line(g << " ^= strcmp(" << a << ", " << b << ") == 0;"); break;
            case 6: line("{ char *" << c << std::to_string(q) << " = strchr(" << x << ", 'a'); if (" << c << std::to_string(q) << ") " << g << " ^= *" << c << std::to_string(q) << "; }"); break;
            case 7: line("if (fgets(" << b << ", " << std::to_string(1 + r.below(13)) << ", stdin)) " << g << " ^= " << b << "[0];"); break;
            default: line("snprintf(" << b << ", " << std::to_string(1 + r.below(12)) << ", \"%d-%s\", " << std::to_string(r.below(99)) << ", " << a << ");");
          }
        }
        line(g << " ^= " << b << "[" << index(12, 1) << "];");
        break;
      }
      case 12: {  // mathematics
        if (!o.floats || o.forClang) break;
        line("double " << a << " = __wardstone_double(" << std::to_string(r.below(9) - 3) << ".0, 20.5);");
        static const char* fn[] = {"sqrt", "fabs", "floor", "ceil", "sin", "cos", "exp", "log", "sqrtf", "fabsf"};
        line("double " << b << " = " << fn[r.below(10)] << "(" << a << (r.chance(50) ? "" : " + 4.0") << ");");
        line("float " << c << " = (float)" << b << " * 0.1f;");
        line(g << " ^= " << c << " < 1.5f ? 1 : (int)" << c << ";");
        break;
      }
      case 8:  // structure by value
        line(S << " " << a << " = {3, 2, 1, 1, 1, {1, 2, 3}, {4, 5}};");
        line(S << " " << b << " = " << o.prefix << "mk(" << a << ", " << expr(1) << ");");
        line(g << " ^= " << b << ".in.y ^ " << a << ".in.y;");
        break;
      case 9: {  // relations between variables
        std::string i = nm("i");
        line("int " << a << " = 0, " << b << " = " << std::to_string(r.below(5)) << ";");
        line("for (int " << i << " = 0; " << i << " < ((int)(" << expr(1) << ") & 15); " << i << "++) { " << a << " += " << std::to_string(1 + r.below(2)) << "; " << b << " += " << std::to_string(1 + r.below(3)) << "; }");
        line("if (" << a << " < " << b << ") " << g << " = " << b << " - " << a << "; else " << g << " = 2 * " << a << " - " << b << ";");
        line("int " << c << " = " << a << " + (" << b << " - " << a << ") / 2;");
        line(g << " ^= " << c << ";");
        break;
      }
      case 10:  // comma, assignment as a value, increments inside expressions
        line("int " << a << " = (" << expr(1) << ", " << expr(1) << "), " << b << ";");
        line(g << " = (" << b << " = (int)(" << a << "), " << b << " & 7) + (" << a << " > 3 ? " << konst() << " : 2);");
        line("unsigned " << c << " = 3u; " << g << " ^= (int)(" << c << "++ + 1u); " << g << " ^= (int)--" << c << ";");
        break;
      default: {  // static local and array parameter passing through a pointer
        line("static int " << a << " = 1;");
        line(a << " = (" << a << " * 3) & 63;");
        line(g << " ^= " << a << ";");
        if (d > 0) stmt(d - 1);
      }
    }
  }
  void stmt(int d) {
    if (r.chance(14)) { idiom(d); return; }
    int c = r.below(34);
    if (c < 8) line(lvalue(2) << " = " << expr(3) << ";");
    else if (c < 10) { static const char* op[] = {"+=", "-=", "^=", "|=", "&="}; std::string l = lvalue(1); line(l << " " << op[r.chance(o.risk * 3) ? r.below(2) : 2 + r.below(3)] << " " << expr(2) << ";"); }
    else if (c == 10) { auto s = pick(true); std::vector<V> q; for (auto& v : s) if (!v.ro && (v.type[0] == 'u' || r.chance(o.risk * 3))) q.push_back(v); if (!q.empty()) line(any(q).name + (r.chance(50) ? "++;" : "--;")); }
    else if (c < 13) declScalar();
    else if (c == 13 && scopes.size() <= 3) input();
    else if (c == 14 && loops == 0) declArray();
    else if (c == 15 && o.pointers) declPtr();
    else if (c == 16 && o.pointers) {
      auto p = ofType("ptr");
      if (!p.empty()) {
        std::string q = any(p).name;
        std::string e = r.chance(50) ? any(p).name : "&" << globals[0].name;
        if (r.chance(o.risk * 2)) e = "0";
        if (r.chance(50)) line("if (" << cond1(2) << ") " << q << " = " << e << ";");
        else line("if (" << q << " != 0) *" << q << " = " << expr(2) << ";");
      }
    }
    else if (c < 20 && d > 0) {
      line("if (" << cond(2) << ") {");
      body(1 + r.below(3), d - 1);
      if (r.chance(50)) { line("} else {"); body(1 + r.below(2), d - 1); }
      line("}");
    } else if (c < 23 && d > 0 && loops < 2) loop(d);
    else if (c == 23 && d > 0) {
      line("switch (" << expr(2) << ") {");
      int n = 1 + r.below(4);
      std::set<int> used;
      for (int k = 0; k < n; k++) {
        int v = r.below(8) - 2;
        if (!used.insert(v).second) continue;
        line("case " << std::to_string(v) << ": ;");
        body(1, d - 1);
        if (r.chance(75)) line("  break;");
      }
      if (r.chance(60)) { line("default: ;"); body(1, d - 1); }
      else line("default: ;");
      line("}");
    } else if (c < 26 && !fns.empty() && loops < 2) {
      const Fn f = any(fns);
      std::string a;
      for (int k = 0; k < f.args; k++) a += (k ? ", " : "") + expr(2);
      if (f.ptr) {
        auto p = ofType("ptr");
        a += ", " << (p.empty() || r.chance(50) ? "&" << globals[0].name : any(p).name);
      }
      std::string t = nm("r");
      line("int " << t << " = " << f.name << "(" << a << ");");
      scopes.back().push_back({t, "int", 0, false});
    } else if (c == 26 && o.floats && !o.forClang) {
      auto f = ofType("double");
      if (f.empty() || r.chance(40)) { V v{nm("d"), "double", 0, false}; line("double " << v.name << " = " << (r.chance(40) ? "__wardstone_double(-10.0, 10.0)" : fexpr(2)) << ";"); scopes.back().push_back(v); }
      else if (r.chance(30)) line("if (" << any(f).name << (r.chance(50) ? " < " : " >= ") << fexpr(1) << ") " << any(f).name << " = " << fexpr(2) << ";");
      else line(any(f).name << " = " << fexpr(3) << ";");
    } else if (c == 27) {
      V v{nm("s"), "S", 0, false};
      auto st = ofType("S");
      if (!st.empty() && r.chance(40)) line("struct " << o.prefix << "S " << v.name << " = " << any(st).name << ";");
      else line("struct " << o.prefix << "S " << v.name << " = {" << konst() << ", 3, 4, 1, -2, {1, 2, 3}, {5, 6}};");
      scopes.back().push_back(v);
    } else if (c == 28 && o.heap && loops == 0 && scopes.size() == 2) {
      std::string p = nm("h"), i = nm("i");
      int n = 1 + r.below(10);
      bool leak = r.chance(o.risk), uaf = r.chance(o.risk);
      line("int *" << p << " = malloc(" << std::to_string(n) << " * sizeof(int));");
      line("if (" << p << " != 0) {");
      ind++;
      line("for (int " << i << " = 0; " << i << " < " << std::to_string(n) << "; " << i << "++) " << p << "[" << i << "] = " << (r.chance(50) ? i : expr(1)) << ";");
      line(p << "[" << index(n, 2) << "] = " << expr(2) << ";");
      line(globals[0].name << " = " << p << "[" << index(n, 2) << "];");
      if (!leak) line("free(" << p << ");");
      if (uaf) line(globals[0].name << " ^= " << p << "[0];");
      ind--;
      line("}");
    } else if (c == 29 && o.strings && !o.forClang) {
      std::string b = nm("b");
      static const char* lit[] = {"\"abc\"", "\"hello\"", "\"\"", "\"x\""};
      int n = r.chance(o.risk) ? 3 : 8;
      line("char " << b << "[" << std::to_string(n) << "];");
      line("strcpy(" << b << ", " << lit[r.below(4)] << ");");
      line(globals[0].name << " = (int)strlen(" << b << ");");
      if (r.chance(40)) line(b << "[" << index(n, 1) << "] = (char)(" << expr(1) << ");");
      if (r.chance(30)) line("memset(" << b << ", " << std::to_string(r.below(2)) << ", " << std::to_string(n) << ");");
      scopes.back().push_back({b, "char", n, false});
    } else if (c == 30 && r.chance(30)) {
      line("__wardstone_check(" << cond(2) << (r.chance(90) ? " || 1" : "") << ");");
    } else if (c == 31) {
      std::string n = nm("u");
      line("union " << o.prefix << "U " << n << ";");
      line(n << ".i = " << expr(2) << ";");
      if (!o.forClang && r.chance(30)) line(globals[0].name << " ^= " << n << ".c[" << index(4, 1) << "];");
      line(globals[0].name << " ^= " << n << (r.chance(50) ? ".i" : ".u") << ";");
    } else if (c == 32 && loops == 0 && scopes.size() == 2 && d > 0) {
      std::string l = nm("L"), k = nm("k");
      line("int " << k << " = 0;");
      line(l << ": ;");
      line(k << "++;");
      body(1, 0);
      line("if (" << k << " < " << std::to_string(2 + r.below(5)) << ") goto " << l << ";");
      scopes.back().push_back({k, "int", 0, true});
    } else if (c == 33 && r.chance(40)) {
      std::string f = nm("f");
      line("int " << f << " = 0;");
      line("if (" << cond1(2) << ") " << f << " = 1;");
      auto p = ofType("ptr");
      line("if (" << f << ") " << lvalue(1) << " = " << expr(1) << ";");
      scopes.back().push_back({f, "int", 0, true});
    } else line(lvalue(1) << " = " << expr(2) << ";");
  }
  std::string run() {
    if (o.prefix.empty() || o.prefix == "") out += "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <math.h>\n";
    out += "struct " << o.prefix << "I { int x; int y; };\n";
    out += "struct " << o.prefix << "S { int a; unsigned char b; short c; unsigned f1 : 3; int f2 : 5; int arr[3]; struct " << o.prefix << "I in; };\n";
    out += "struct " << o.prefix << "L { int v; struct " << o.prefix << "L *next; };\n";
    out += "static struct " << o.prefix << "S " << o.prefix << "mk(struct " << o.prefix << "S s, int v) { s.in.y = v; s.f1 ^= 1; return s; }\n";
    out += "union " << o.prefix << "U { int i; unsigned u; unsigned char c[4]; };\n";
    int ng = 2 + r.below(3);
    for (int k = 0; k < ng; k++) {
      V v{nm("g"), k == 0 ? "int" : itype(), k == 1 ? 2 + r.below(8) : 0, false};
      globals.push_back(v);
      line((r.chance(50) ? "static " : "") << v.type << " " << v.name << (v.arr ? "[" << std::to_string(v.arr) << "]" : "") << (v.arr ? "" : " = " << std::to_string(r.below(10))) << ";");
    }
    int nf = r.below(4);
    for (int f = 0; f < nf; f++) {
      Fn fn{nm("f"), 1 + r.below(3), o.pointers && r.chance(30)};
      std::string ps;
      scopes.emplace_back();
      for (int k = 0; k < fn.args; k++) { V v{nm("x"), k == 0 ? "int" : itype(), 0, false}; ps += (k ? ", " : "") << v.type << " " << v.name; scopes.back().push_back(v); }
      if (fn.ptr) { V v{nm("q"), "ptr", 0, false}; ps += ", int *" << v.name; scopes.back().push_back(v); }
      line("static int " << fn.name << "(" << ps << ") {");
      scopes.emplace_back();
      ind++;
      bool rec = o.recursion && r.chance(25);
      if (rec) {
        std::string x = scopes[0][0].name, t = nm("r"), args;
        line("if (" << x << " <= 0 || " << x << " > 12) return " << expr(1) << ";");
        std::string loc = nm("w");
        line("int " << loc << " = " << expr(1) << ";");
        for (int k = 1; k < fn.args; k++) args += ", " << expr(1);
        if (fn.ptr) args += r.chance(50) ? ", &" << loc : ", " << scopes[0].back().name;
        line("int " << t << " = " << fn.name << "(" << x << " - 1" << args << ");");
        scopes.back().push_back({t, "int", 0, false});
        scopes.back().push_back({loc, "int", 0, false});
      }
      int n = 2 + r.below(std::max(1, o.size / 2));
      for (int k = 0; k < n; k++) stmt(2);
      if (r.chance(20)) line("if (" << cond1(2) << ") return " << expr(1) << ";");
      line("return (int)(" << expr(2) << ");");
      ind--;
      line("}");
      scopes.clear();
      fns.push_back(fn);
    }
    line("int " << (o.prefix.empty() ? std::string("main") : o.prefix << "main") << "(void) {");
    scopes.emplace_back();
    scopes.emplace_back();
    ind++;
    input();
    int n = 3 + r.below(o.size);
    for (int k = 0; k < n; k++) stmt(3);
    line("return (int)((unsigned)(" << globals[0].name << ") & 127u);");
    ind--;
    line("}");
    return out;
  }
};
}  // namespace

std::string generate(u64 seed, const GenOptions& o) {
  Gen g(seed, o);
  return g.run();
}

std::string generateLarge(u64 seed, int lines) {
  std::string out = "#include <math.h>\n#include <stdlib.h>\n#include <string.h>\n", calls;
  Rng r(seed);
  int count = 1, k = 0;
  while (count < lines) {
    GenOptions o;
    o.prefix = "m" << std::to_string(k++) << "_";
    o.size = 10;
    o.risk = 0;
    o.heap = o.strings = false;
    std::string p = generate(r.next(), o);
    for (char c : p) count += c == '\n';
    out += p;
    calls += "  if (__wardstone_int(0, 1)) acc ^= " << o.prefix << "main();\n";
  }
  return out << "int main(void) {\n  int acc = 0;\n" << calls << "  return acc & 127;\n}\n";
}

}  // namespace ws
