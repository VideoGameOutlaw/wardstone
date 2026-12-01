#include <cctype>
#include <cmath>
#include <cstdio>
#include <cstring>
#include "interp.hpp"

namespace ws {



int Interp::byteAt(u64 p, i64 k, Loc l) {
  if (p == 0) error(AK::NullDeref, l);
  auto [o, off] = access(enc(pobj(p), poff(p) + k), 1, 1, l, false);
  if (objs[o].init[off] != 0xFF) error(AK::Uninit, l);
  return objs[o].bytes[off];
}

std::string Interp::cstr(u64 p, Loc l) {
  std::string s;
  for (i64 k = 0;; k++) {
    int c = byteAt(p, k, l);
    if (!c) return s;
    s += (char)c;
  }
}

void Interp::format(std::string& o, const std::vector<CVal>& a, const Instr& in, size_t at, Loc l) {
  std::string f = cstr((u64)a[at].i, l);
  size_t k = at + 1;
  for (size_t i = 0; i < f.size(); i++) {
    if (f[i] != '%') { o += f[i]; continue; }
    if (++i >= f.size()) break;
    if (f[i] == '%') { o += '%'; continue; }
    std::string spec = "%";
    while (i < f.size() && strchr("-+ #0123456789.", f[i])) spec += f[i++];
    int lng = 0;
    while (i < f.size() && (f[i] == 'l' || f[i] == 'z' || f[i] == 'h')) { if (f[i] != 'h') lng++; i++; }
    if (i >= f.size() || k >= a.size()) error(AK::BadCall, l, "format does not match the arguments");
    char c = f[i], buf[512];
    const CVal& v = a[k];
    Type* ty = in.args[k]->ty;
    k++;
    if (strchr("dicuxXo", c)) {
      if (!ty->isInt()) error(AK::BadCall, l, "format does not match the arguments");
      if ((lng ? 8 : 4) != ty->size) error(AK::BadCall, l, "format does not match the arguments");
      if (c == 'c') snprintf(buf, sizeof buf, (spec + "c").c_str(), (int)v.i);
      else snprintf(buf, sizeof buf, (spec + (lng ? "ll" : "") + c).c_str(), lng ? (long long)v.i : (int)v.i);
    } else if (strchr("fegEG", c)) {
      if (ty->k != TK::Float) error(AK::BadCall, l, "format does not match the arguments");
      snprintf(buf, sizeof buf, (spec + c).c_str(), v.f);
    } else if (c == 's') {
      if (!ty->isPtr()) error(AK::BadCall, l, "format does not match the arguments");
      snprintf(buf, sizeof buf, (spec + "s").c_str(), cstr((u64)v.i, l).c_str());
    } else if (c == 'p') snprintf(buf, sizeof buf, "%p", (void*)(uintptr_t)v.i);
    else error(AK::BadCall, l, "unsupported format");
    o += buf;
  }
}

CVal Interp::builtin(const Func& f, const Instr& in, std::vector<CVal>& a) {
  Loc l = in.loc;
  CVal r;
  auto P_ = [&](size_t k) { return (u64)a[k].i; };
  auto flt = [&](double v, double x) {
    r.isF = true;
    if (std::isnan(v) && !std::isnan(x)) error(AK::FloatNan, l);
    if (std::isinf(v) && !std::isinf(x)) error(AK::FloatOverflow, l);
    r.f = v;
    return r;
  };
  auto newHeap = [&](u64 n, bool zero) {
    size_t idx = allocs++;
    if (f.bi != BI::Realloc) lastAlloc[in.id] = -1;
    for (int m : mallocFails) if (m == (int)idx) { r.i = 0; return; }
    if (n > 16000000) { r.i = 0; return; }
    int o = alloc((i64)n, -1);
    objs[o].heap = true;
    objs[o].site = in.id;
    lastAlloc[in.id] = o;
    if (zero) { std::fill(objs[o].bytes.begin(), objs[o].bytes.end(), 0); std::fill(objs[o].init.begin(), objs[o].init.end(), 0xFF); }
    r.i = enc(o, 0);
  };
  auto region = [&](u64 p, i128 n, bool w) -> std::pair<int, i64> {
    if (n > 100000000) error(AK::OutOfBounds, l);
    return access(p, (i64)n, 1, l, w);
  };
  auto chkFree = [&](u64 p) {
    int o = pobj(p);
    if (o < 0 || o >= (int)objs.size() || !objs[o].heap) error(AK::InvalidFree, l);
    if (!objs[o].alive) error(AK::DoubleFree, l);
    if (poff(p) != 0) error(AK::InvalidFree, l);
    return o;
  };
  auto kill = [&](int o) { objs[o].alive = false; objs[o].bytes.clear(); objs[o].init.clear(); };
  auto put = [&](u64 d, const std::string& s, size_t n) {
    for (size_t k = 0; k < n; k++) { CVal c; c.i = k < s.size() ? (unsigned char)s[k] : 0; storeAt(enc(pobj(d), poff(d) + (i64)k), P.unit->types.UChar, -1, 0, c, l); }
  };
  auto cmp = [&](i64 n, bool str) {
    for (i64 k = 0; k < n; k++) {
      int x = byteAt(P_(0), k, l), y = byteAt(P_(1), k, l);
      if (x != y) { r.i = x < y ? -1 : 1; return; }
      if (str && !x) break;
    }
    r.i = 0;
  };
  switch (f.bi) {
    case BI::WsInt: case BI::WsLong: if (a[0].i > a[1].i) throw Halt{RunEnd::AssumeFailed}; r.i = input(a[0].i, a[1].i, l); return r;
    case BI::WsDouble: {
      if (!(a[0].f <= a[1].f)) throw Halt{RunEnd::AssumeFailed};
      i128 k = input(0, 1000, l);
      r.isF = true;
      r.f = k == 0 ? a[0].f : k == 1000 ? a[1].f : std::min(a[1].f, std::max(a[0].f, a[0].f + (a[1].f - a[0].f) * ((double)k / 1000)));
      return r;
    }
    case BI::WsCheck: if (a[0].i == 0) error(AK::Assertion, l); return r;
    case BI::WsAssume: if (a[0].i == 0) throw Halt{RunEnd::AssumeFailed}; return r;
    case BI::WsTaint: r.i = input(-2147483648LL, 2147483647, l); return r;
    case BI::WsSink: return r;
    case BI::Malloc: newHeap((u64)a[0].i, false); return r;
    case BI::Calloc: {
      u128 n = (u128)(u64)a[0].i * (u64)a[1].i;
      newHeap(n > 16000000 ? 16000001 : (u64)n, true);
      return r;
    }
    case BI::Realloc: {
      u64 p = P_(0);
      if (p == 0) { newHeap((u64)a[1].i, false); return r; }
      int o = chkFree(p);
      newHeap((u64)a[1].i, false);
      if (r.i != 0) {
        int q = pobj((u64)r.i);
        size_t n = (size_t)std::min(objs[o].size, objs[q].size);
        std::copy(objs[o].bytes.begin(), objs[o].bytes.begin() + n, objs[q].bytes.begin());
        std::copy(objs[o].init.begin(), objs[o].init.begin() + n, objs[q].init.begin());
        kill(o);
      }
      return r;
    }
    case BI::Free: if (P_(0)) kill(chkFree(P_(0))); return r;
    case BI::Exit: exitCode = a[0].i & 255; throw Halt{RunEnd::Exited};
    case BI::Abort: throw Halt{RunEnd::Aborted};
    case BI::Memcpy: case BI::Memmove: {
      i128 n = a[2].i;
      auto [d, df] = region(P_(0), n, true);
      auto [s, sf] = region(P_(1), n, false);
      if (f.bi == BI::Memcpy && n > 0 && d == s && df < sf + (i64)n && sf < df + (i64)n) error(AK::Overlap, l);
      if (n > 0) {
        memmove(&objs[d].bytes[df], &objs[s].bytes[sf], (size_t)n);
        memmove(&objs[d].init[df], &objs[s].init[sf], (size_t)n);
      }
      return a[0];
    }
    case BI::Memset: {
      auto [d, df] = region(P_(0), a[2].i, true);
      if (a[2].i > 0) {
        memset(&objs[d].bytes[df], (int)(a[1].i & 255), (size_t)a[2].i);
        memset(&objs[d].init[df], 0xFF, (size_t)a[2].i);
      }
      return a[0];
    }
    case BI::Memcmp: region(P_(0), a[2].i, false); region(P_(1), a[2].i, false); cmp((i64)a[2].i, false); return r;
    case BI::Strlen: r.i = (i128)cstr(P_(0), l).size(); return r;
    case BI::Strcpy: case BI::Strcat: {
      std::string s = cstr(P_(1), l);
      u64 d = P_(0);
      if (f.bi == BI::Strcat) { size_t n = cstr(d, l).size(); d = enc(pobj(d), poff(d) + (i64)n); }
      else if (d == 0) error(AK::NullDeref, l);
      if (pobj(d) == pobj(P_(1))) {
        i64 x = poff(d), y = poff(P_(1)), n = (i64)s.size() + 1;
        if (x < y + n && y < x + n) error(AK::Overlap, l);
      }
      put(d, s, s.size() + 1);
      return a[0];
    }
    case BI::Strncpy: {
      u64 d = P_(0);
      i128 n = a[2].i;
      region(d, n, true);
      std::string s;
      for (i64 k = 0; k < (i64)n; k++) { int c = byteAt(P_(1), k, l); if (!c) break; s += (char)c; }
      put(d, s, (size_t)n);
      return a[0];
    }
    case BI::Strcmp: cmp(1ll << 40, true); return r;
    case BI::Strncmp: cmp((i64)std::min<i128>(a[2].i, (i128)1 << 40), true); return r;
    case BI::Strchr: {
      std::string s = cstr(P_(0), l);
      for (size_t k = 0; k <= s.size(); k++) if ((k < s.size() ? (unsigned char)s[k] : 0) == (a[1].i & 255)) { r.i = enc(pobj(P_(0)), poff(P_(0)) + (i64)k); return r; }
      return r;
    }
    case BI::Printf: format(out, a, in, 0, l); return r;
    case BI::Fprintf: { std::string s; format(s, a, in, 1, l); return r; }
    case BI::Snprintf: {
      std::string s;
      format(s, a, in, 2, l);
      r.i = (i128)s.size();
      if (a[1].i > 0) {
        size_t n = std::min<size_t>(s.size(), (size_t)a[1].i - 1);
        if (P_(0) == 0) error(AK::NullDeref, l);
        put(P_(0), s.substr(0, n), n + 1);
      }
      return r;
    }
    case BI::Puts: out += cstr(P_(0), l) + "\n"; return r;
    case BI::Putchar: out += (char)a[0].i; r.i = a[0].i & 255; return r;
    case BI::Getchar: r.i = input(-1, 255, l); return r;
    case BI::Fgets: {
      if (a[1].i < 1) return r;
      i128 n = input(-1, std::min<i128>(a[1].i - 1, 40), l);
      if (n < 0) return r;
      std::string s;
      for (int k = 0; k < (int)n; k++) s += (char)input(1, 255, l);
      put(P_(0), s, s.size() + 1);
      return a[0];
    }
    case BI::Abs: case BI::Labs:
      if (a[0].i == f.ty->elem->minVal()) error(AK::Overflow, l);
      r.i = a[0].i < 0 ? -a[0].i : a[0].i;
      return r;
    case BI::Atoi: {
      std::string s = cstr(P_(0), l);
      size_t k = 0;
      while (k < s.size() && isspace((unsigned char)s[k])) k++;
      bool neg = false;
      if (k < s.size() && (s[k] == '-' || s[k] == '+')) neg = s[k++] == '-';
      i128 v = 0;
      while (k < s.size() && isdigit((unsigned char)s[k])) { v = v * 10 + (s[k++] - '0'); if (v > 2147483648LL) error(AK::Overflow, l); }
      r.i = neg ? -v : v;
      if (r.i > 2147483647) error(AK::Overflow, l);
      return r;
    }
    case BI::Rand: r.i = input(0, 2147483647, l); return r;
    case BI::Srand: return r;
    case BI::Getenv: return r;
    case BI::System: cstr(P_(0), l); return r;
    case BI::Sqrt: return flt(std::sqrt(a[0].f), a[0].f);
    case BI::Sqrtf: return flt((double)std::sqrt((float)a[0].f), a[0].f);
    case BI::Fabs: case BI::Fabsf: return flt(std::fabs(a[0].f), a[0].f);
    case BI::Floor: return flt(std::floor(a[0].f), a[0].f);
    case BI::Ceil: return flt(std::ceil(a[0].f), a[0].f);
    case BI::Sin: return flt(std::sin(a[0].f), a[0].f);
    case BI::Cos: return flt(std::cos(a[0].f), a[0].f);
    case BI::Exp: return flt(std::exp(a[0].f), a[0].f);
    case BI::Log: return flt(std::log(a[0].f), a[0].f);
    case BI::Isx: {
      int c = (int)a[0].i;
      if (c < -1 || c > 255) error(AK::OutOfBounds, l, "character class of " + str128(a[0].i));
      const std::string& n = f.name;
      r.i = c < 0 ? 0 : n == "isdigit" ? isdigit(c) : n == "isalpha" ? isalpha(c) : n == "isspace" ? isspace(c) : n == "isupper" ? isupper(c) : n == "islower" ? islower(c) : isalnum(c);
      r.i = r.i != 0;
      return r;
    }
    case BI::Tox: {
      int c = (int)a[0].i;
      if (c < -1 || c > 255) error(AK::OutOfBounds, l, "character class of " + str128(a[0].i));
      r.i = c < 0 ? c : f.name == "toupper" ? toupper(c) : tolower(c);
      return r;
    }
    default: throw Halt{RunEnd::Unsupported};
  }
}

}  // namespace ws
