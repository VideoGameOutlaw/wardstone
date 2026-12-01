// Lexer. Comments of the form //@ ... and /*@ ... */ become annotation tokens.
#include <cctype>
#include <cstdlib>
#include <cmath>
#include "ast.hpp"

namespace ws {

namespace {
struct Lexer {
  Unit& u;
  std::string s;
  std::vector<std::pair<int, int>> pos;  // line and column of each byte after splicing
  int file;
  size_t i = 0;
  std::vector<Token> out;

  Loc at(size_t p) const {
    Loc l;
    l.file = file;
    if (p < pos.size()) { l.line = pos[p].first; l.col = pos[p].second; }
    else if (!pos.empty()) { l.line = pos.back().first; l.col = pos.back().second + 1; }
    else { l.line = 1; l.col = 1; }
    return l;
  }

  int escape() {
    Loc l = at(i);
    char c = i < s.size() ? s[i++] : 0;
    switch (c) {
      case 'n': return '\n'; case 't': return '\t'; case 'r': return '\r'; case 'a': return 7;
      case 'b': return 8; case 'f': return 12; case 'v': return 11;
      case '\\': case '\'': case '"': case '?': return c;
      case 'x': {
        int v = 0, n = 0;
        while (i < s.size() && isxdigit((unsigned char)s[i])) {
          char h = s[i++];
          v = (v * 16 + (isdigit((unsigned char)h) ? h - '0' : (tolower(h) - 'a' + 10))) & 0xffff;
          n++;
        }
        if (!n || v > 255) throw CompileError(l, "bad hexadecimal escape");
        return v;
      }
      default:
        if (c >= '0' && c <= '7') {
          int v = c - '0';
          for (int n = 0; n < 2 && i < s.size() && s[i] >= '0' && s[i] <= '7'; n++) v = v * 8 + (s[i++] - '0');
          if (v > 255) throw CompileError(l, "octal escape out of range");
          return v;
        }
        throw CompileError(l, "unknown escape sequence");
    }
  }

  void number(Token& t) {
    size_t b = i;
    while (i < s.size() && (isalnum((unsigned char)s[i]) || s[i] == '.' || s[i] == '_' ||
           ((s[i] == '+' || s[i] == '-') && (s[i-1] == 'e' || s[i-1] == 'E' || s[i-1] == 'p' || s[i-1] == 'P') &&
            !(s[b] == '0' && b + 1 < s.size() && (s[b+1] == 'x' || s[b+1] == 'X') && (s[i-1] == 'e' || s[i-1] == 'E'))))) i++;
    t.s = s.substr(b, i - b);
    bool hex = t.s.size() > 1 && t.s[0] == '0' && (t.s[1] == 'x' || t.s[1] == 'X');
    bool flt = t.s.find('.') != std::string::npos || t.s.find_first_of(hex ? "pP" : "eE") != std::string::npos;
    if (flt) {
      char* e;
      t.k = T::Float;
      t.fv = strtod(t.s.c_str(), &e);
      std::string suf = e;
      if (suf == "f" || suf == "F") { t.ty = u.types.Float; t.fv = (double)strtof(t.s.c_str(), &e); }
      else if (suf.empty()) t.ty = u.types.Double;
      else if (suf == "l" || suf == "L") throw CompileError(t.loc, "long double is not supported");
      else throw CompileError(t.loc, "bad floating constant '" + t.s + "'");
      return;
    }
    size_t p = hex ? 2 : 0;
    int base = hex ? 16 : (t.s[0] == '0' ? 8 : 10);
    if (hex && t.s.size() == 2) throw CompileError(t.loc, "bad integer constant");
    u128 v = 0;
    for (; p < t.s.size(); p++) {
      char c = (char)tolower(t.s[p]);
      int d = isdigit((unsigned char)c) ? c - '0' : (hex && c >= 'a' && c <= 'f') ? c - 'a' + 10 : 99;
      if (d >= base) break;
      v = v * base + d;
      if (v >> 64) throw CompileError(t.loc, "integer constant is too large");
    }
    bool U = false;
    int L = 0;
    for (; p < t.s.size(); p++) {
      char c = t.s[p];
      if ((c == 'u' || c == 'U') && !U) U = true;
      else if ((c == 'l' || c == 'L') && L < 2) L++;
      else throw CompileError(t.loc, "bad integer constant '" + t.s + "'");
    }
    t.k = T::Int;
    t.iv = (i128)v;
    auto& ty = u.types;
    if (!U && !L && t.iv <= ty.Int->maxVal()) t.ty = ty.Int;
    else if (!L && (U || base != 10) && t.iv <= ty.UInt->maxVal()) t.ty = ty.UInt;
    else if (!U && t.iv <= ty.Long->maxVal()) t.ty = ty.Long;
    else if (U || base != 10) t.ty = ty.ULong;
    else throw CompileError(t.loc, "integer constant is too large for long");
  }

  void run() {
    static const char* puncts[] = {"...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
                                   "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##"};
    bool bol = true, space = false;
    while (i < s.size()) {
      char c = s[i];
      if (c == '\n') { bol = true; space = true; i++; continue; }
      if (c == ' ' || c == '\t' || c == '\r' || c == '\f' || c == '\v') { space = true; i++; continue; }
      if (c == '/' && i + 1 < s.size() && (s[i+1] == '/' || s[i+1] == '*')) {
        size_t b = i;
        bool line = s[i+1] == '/';
        size_t e = line ? s.find('\n', i) : s.find("*/", i + 2);
        if (e == std::string::npos) {
          if (!line) throw CompileError(at(b), "unterminated comment");
          e = s.size();
        }
        if (b + 2 < s.size() && s[b+2] == '@' && e > b + 3) {
          Token t;
          t.k = T::Annot;
          t.s = s.substr(b + 3, e - b - 3);
          t.loc = at(b);
          t.bol = bol; t.space = true;
          out.push_back(t);
          bol = false;
        }
        i = line ? e : e + 2;
        space = true;
        continue;
      }
      Token t;
      t.loc = at(i);
      t.bol = bol; t.space = space;
      bol = space = false;
      if (isalpha((unsigned char)c) || c == '_') {
        size_t b = i;
        while (i < s.size() && (isalnum((unsigned char)s[i]) || s[i] == '_')) i++;
        t.k = T::Ident;
        t.s = s.substr(b, i - b);
        if (t.s == "L" || t.s == "u" || t.s == "U" || t.s == "u8")
          if (i < s.size() && (s[i] == '"' || s[i] == '\'')) throw CompileError(t.loc, "wide literals are not supported");
      } else if (isdigit((unsigned char)c) || (c == '.' && i + 1 < s.size() && isdigit((unsigned char)s[i+1]))) {
        number(t);
      } else if (c == '"') {
        i++;
        t.k = T::Str;
        while (true) {
          if (i >= s.size() || s[i] == '\n') throw CompileError(t.loc, "unterminated string");
          if (s[i] == '"') { i++; break; }
          if (s[i] == '\\') { i++; t.s += (char)escape(); }
          else t.s += s[i++];
        }
      } else if (c == '\'') {
        i++;
        if (i >= s.size() || s[i] == '\n' || s[i] == '\'') throw CompileError(t.loc, "bad character constant");
        int v;
        if (s[i] == '\\') { i++; v = escape(); } else v = (unsigned char)s[i++];
        if (i >= s.size() || s[i] != '\'') throw CompileError(t.loc, "bad character constant");
        i++;
        t.k = T::Int;
        t.iv = (signed char)v;
        t.ty = u.types.Int;
        t.s = "'";
      } else {
        t.k = T::Punct;
        for (auto p : puncts) {
          size_t n = std::string(p).size();
          if (s.compare(i, n, p) == 0) { t.s = p; i += n; break; }
        }
        if (t.s.empty()) {
          if (!strchr_("{}[]()<>+-*/%&|^~!=?:;,.#", c)) throw CompileError(t.loc, "unexpected character");
          t.s = std::string(1, c);
          i++;
        }
      }
      out.push_back(t);
    }
  }
  static bool strchr_(const char* set, char c) {
    for (; *set; set++) if (*set == c) return true;
    return false;
  }
};
}  // namespace

std::vector<Token> lexFile(Unit& u, const std::string& text, int file) {
  Lexer lx{u, {}, {}, file, 0, {}};
  int line = 1, col = 1;
  for (size_t k = 0; k < text.size(); k++) {
    if (text[k] == '\\' && k + 1 < text.size() && text[k+1] == '\n') { k++; line++; col = 1; continue; }
    if (text[k] == '\0') { Loc l; l.file = file; l.line = line; l.col = col; throw CompileError(l, "NUL byte in source"); }
    lx.s += text[k];
    lx.pos.push_back({line, col});
    if (text[k] == '\n') { line++; col = 1; } else col++;
  }
  lx.run();
  return lx.out;
}

}  // namespace ws
