#include "report.hpp"

#include <algorithm>
#include <sstream>

namespace ws {

bool isNote(AK k) { return k == AK::Unreachable || k == AK::NoTermination; }

std::vector<const Alarm*> sortedAlarms(const Abs& A, bool notes) {
  // One entry per kind and place, keeping the strongest verdict.
  std::map<std::pair<Loc, int>, const Alarm*> best;
  for (auto& [k, a] : A.alarms) {
    if (isNote(a.kind) != notes) continue;
    auto key = std::make_pair(a.loc, (int)a.kind);
    auto it = best.find(key);
    if (it == best.end() || (a.definite && !it->second->definite) || (a.witnessed && !it->second->witnessed && !it->second->definite)) best[key] = &a;
  }
  std::vector<const Alarm*> r;
  for (auto& [k, a] : best) r.push_back(a);
  return r;
}

Summary summarise(const Abs& A) {
  Summary s;
  for (auto& [k, c] : A.checks) { s.checks++; s.proved += c.status == 1; }
  for (auto* a : sortedAlarms(A, false)) { s.alarms++; s.definite += a->definite; s.witnessed += a->witnessed; }
  s.notes = sortedAlarms(A, true).size();
  return s;
}

static std::string verdict(const Alarm& a) { return isNote(a.kind) ? "note" : a.definite ? "definite" : a.witnessed ? "witnessed" : "possible"; }

static std::string srcLine(const Program& P, Loc l) {
  if (l.file < 0 || l.file >= (int)P.unit->fileText.size()) return "";
  std::istringstream in(P.unit->fileText[(size_t)l.file]);
  std::string s;
  for (int k = 0; k < l.line; k++) if (!std::getline(in, s)) return "";
  return s;
}

std::string reportText(const Abs& A, bool explain) {
  std::string o;
  for (int n = 0; n < 2; n++) for (auto* a : sortedAlarms(A, n)) {
    o += A.P.locStr(a->loc) + ": " + verdict(*a) + ": " + akText(a->kind) + " [" + akName(a->kind) + "]" + (a->detail.empty() ? "" : ": " + a->detail) + "\n";
    std::string s = srcLine(A.P, a->loc);
    if (!s.empty()) {
      std::string caret;
      for (int k = 0; k + 1 < a->loc.col && k < (int)s.size(); k++) caret += s[(size_t)k] == '\t' ? '\t' : ' ';
      o += "    " + s + "\n    " + caret + "^\n";
    }
    if (explain) {
      for (auto& p : a->path) o += "    path: " + p + "\n";
      for (auto& f : a->facts) o += "    fact: " + f + "\n";
      for (auto& f : a->precond) o += "    necessary: " + f + "\n";
    }
  }
  Summary s = summarise(A);
  for (auto& n : A.notes) o += "note: " + n + "\n";
  o += std::to_string(s.checks) + " checks, " + std::to_string(s.proved) + " proved, " + std::to_string(s.alarms) + " alarms (" + std::to_string(s.definite) + " definite, " +
       std::to_string(s.witnessed) + " witnessed), " + std::to_string(s.notes) + " notes\n";
  return o;
}

static std::string strList(const std::vector<std::string>& v) {
  std::string o = "[";
  for (size_t k = 0; k < v.size(); k++) o += (k ? "," : "") + jsonStr(v[k]);
  return o + "]";
}

std::string reportJson(const Abs& A) {
  Summary s = summarise(A);
  std::string o = "{\"tool\":\"wardstone\",\"checks\":" + std::to_string(s.checks) + ",\"proved\":" + std::to_string(s.proved) + ",\"alarms\":[";
  bool first = true;
  for (int n = 0; n < 2; n++) for (auto* a : sortedAlarms(A, n)) {
    o += std::string(first ? "" : ",") + "{\"kind\":" + jsonStr(akName(a->kind)) + ",\"verdict\":" + jsonStr(verdict(*a)) + ",\"file\":" + jsonStr(A.P.unit->files[(size_t)a->loc.file]) +
         ",\"line\":" + std::to_string(a->loc.line) + ",\"col\":" + std::to_string(a->loc.col) + ",\"cwe\":" + std::to_string(akCwe(a->kind)) + ",\"message\":" + jsonStr(akText(a->kind)) +
         ",\"detail\":" + jsonStr(a->detail) + ",\"path\":" + strList(a->path) + ",\"facts\":" + strList(a->facts) + ",\"necessary\":" + strList(a->precond) + ",\"witness\":" ;
    if (a->witnessed) { o += "["; for (size_t k = 0; k < a->witness.size(); k++) o += (k ? "," : "") + str128(a->witness[k]); o += "]"; } else o += "null";
    o += "}";
    first = false;
  }
  return o + "],\"notes\":" + strList(A.notes) + "}\n";
}

std::string reportSarif(const Abs& A) {
  std::string rules, results;
  for (int k = 0; k < (int)AK::Count; k++)
    rules += std::string(k ? "," : "") + "{\"id\":" + jsonStr(akName((AK)k)) + ",\"shortDescription\":{\"text\":" + jsonStr(akText((AK)k)) + "},\"properties\":{\"cwe\":\"CWE-" + std::to_string(akCwe((AK)k)) + "\"}}";
  bool first = true;
  for (int n = 0; n < 2; n++) for (auto* a : sortedAlarms(A, n)) {
    std::string lv = isNote(a->kind) ? "note" : a->definite || a->witnessed ? "error" : "warning";
    std::string loc = "{\"physicalLocation\":{\"artifactLocation\":{\"uri\":" + jsonStr(A.P.unit->files[(size_t)a->loc.file]) + "},\"region\":{\"startLine\":" + std::to_string(std::max(1, a->loc.line)) + ",\"startColumn\":" + std::to_string(std::max(1, a->loc.col)) + "}}}";
    std::string flow;
    for (auto& p : a->path) flow += std::string(flow.empty() ? "" : ",") + "{\"location\":{\"message\":{\"text\":" + jsonStr(p) + "}}}";
    results += std::string(first ? "" : ",") + "{\"ruleId\":" + jsonStr(akName(a->kind)) + ",\"level\":\"" + lv + "\",\"message\":{\"text\":" + jsonStr(std::string(akText(a->kind)) + (a->detail.empty() ? "" : ": " + a->detail)) + "},\"locations\":[" + loc + "]" +
               (flow.empty() ? "" : ",\"codeFlows\":[{\"threadFlows\":[{\"locations\":[" + flow + "]}]}]") + "}";
    first = false;
  }
  return "{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"wardstone\",\"version\":\"0.1.0\",\"rules\":[" + rules + "]}},\"results\":[" + results + "]}]}\n";
}

std::string reportHtml(const Abs& A) {
  Summary s = summarise(A);
  std::string o = "<!doctype html><html lang=\"en\"><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>Wardstone report</title><style>"
    "body{font:16px/1.5 Georgia,serif;margin:0;background:#f3ead7;color:#2b241a}main{max-width:60rem;margin:0 auto;padding:1rem}pre{overflow-x:auto;background:#fbf6ea;border:1px solid #bfae8c;padding:.5rem;font:13px/1.5 ui-monospace,monospace}"
    ".a{border-left:6px solid #a8752a;padding:.1rem .8rem;margin:1rem 0;background:#fbf6ea}.definite,.witnessed{border-color:#a32626}.note{border-color:#6b7a5a}li{margin:.1rem 0}h2{margin-bottom:.2rem}</style><main><h1>Wardstone report</h1><p>" +
    std::to_string(s.checks) + " checks, " + std::to_string(s.proved) + " proved, " + std::to_string(s.alarms) + " alarms, " + std::to_string(s.notes) + " notes.</p>";
  for (int n = 0; n < 2; n++) for (auto* a : sortedAlarms(A, n)) {
    o += "<section class=\"a " + verdict(*a) + "\"><h2>" + verdict(*a) + ": " + akName(a->kind) + "</h2><p>" + htmlEsc(A.P.locStr(a->loc)) + " &mdash; " + htmlEsc(akText(a->kind)) + (a->detail.empty() ? "" : ": " + htmlEsc(a->detail)) + "</p><pre>" +
         std::to_string(a->loc.line) + "  " + htmlEsc(srcLine(A.P, a->loc)) + "</pre>";
    auto list = [&](const char* t, const std::vector<std::string>& v) {
      if (v.empty()) return;
      o += std::string("<p>") + t + "</p><ul>";
      for (auto& x : v) o += "<li>" + htmlEsc(x) + "</li>";
      o += "</ul>";
    };
    list("Path", a->path);
    list("Values", a->facts);
    list("Necessary conditions", a->precond);
    o += "</section>";
  }
  return o + "</main></html>\n";
}

static State joined(const std::vector<State>& v) {
  State s;
  for (auto& x : v) s = s.join(x);
  return s;
}

static void octConstraints(const Abs& A, int f, const Octagon& oc, std::vector<std::string>& out) {
  auto& inf = A.info[(size_t)f];
  auto nm = [&](int k) {
    const PackVar& p = inf.pack[(size_t)k];
    return p.kind == 0 ? A.P.var(p.var).name : std::string(p.kind == 1 ? "init(" : "count(") + A.baseName(p.base) + ")";
  };
  for (int x = 0; x < oc.n; x++) for (int y = x + 1; y < oc.n; y++)
    for (int sx = 1; sx >= -1; sx -= 2) for (int sy = 1; sy >= -1; sy -= 2) {
      i64 c = oc.bound(x, sx, y, sy);
      if (c == Octagon::INF) continue;
      // skip what the two separate bounds already say
      i64 bx = sx > 0 ? oc.upper(x) : oc.lower(x), by = sy > 0 ? oc.upper(y) : oc.lower(y);
      bool fx = bx != Octagon::INF && bx != -Octagon::INF, fy = by != Octagon::INF && by != -Octagon::INF;
      if (fx && fy && (i128)bx * sx + (i128)by * sy <= c) continue;
      out.push_back((sx < 0 ? "-" : "") + nm(x) + (sy < 0 ? " - " : " + ") + nm(y) + " <= " + std::to_string(c));
    }
}

std::string invariantsText(const Abs& A, const std::string& fn) {
  std::string o;
  for (auto& [k, v] : A.inv) {
    const Func& F = A.P.funcs[(size_t)k.first];
    if (k.first == A.P.initFn || (!fn.empty() && F.name != fn)) continue;
    State s = joined(v);
    if (s.bot) continue;
    o += F.name + " block " + std::to_string(k.second) + " (line " + std::to_string(F.blocks[(size_t)k.second].loc.line) + ")\n";
    for (int b = 0; b < A.deadBase(); b++) {
      if (b >= A.nv && b < A.nv + A.nf) continue;
      if (b < A.nv && ((!A.P.var(b).global && A.P.var(b).owner != k.first) || A.P.var(b).readOnly || A.P.var(b).temp)) continue;
      ObjP p = s.get(b);
      if (!p || p->alive == 0) continue;
      int shown = 0;
      for (auto& c : p->cells) {
        if (++shown > 12) { o += "    ...\n"; break; }
        std::string at = c.off || p->cells.size() > 1 || (b < A.nv && !A.P.var(b).ty->isScalar()) ? "@" + std::to_string(c.off / 8) + (c.off % 8 ? "." + std::to_string(c.off % 8) : "") : "";
        o += "    " + A.baseName(b) + at + (p->stride ? " (every " + std::to_string(p->stride) + " bytes)" : "") + " : " + c.v.str(A.namer()) + "\n";
      }
    }
    std::vector<std::string> cs;
    if (s.oct) { Octagon oc = *s.oct; oc.close(); octConstraints(A, k.first, oc, cs); }
    for (auto& c : cs) o += "    " + c + "\n";
    if (s.poly) {
      std::vector<std::string> names;
      for (int x : A.info[(size_t)k.first].polyVars) names.push_back(A.P.var(x).name);
      std::string t = s.poly->str(names);
      if (!t.empty()) o += "    polyhedron: " + t + "\n";
    }
  }
  return o;
}

std::string invariantsJson(const Abs& A, const std::string& fn) {
  std::string o = "{\"points\":[";
  bool first = true;
  for (auto& [k, v] : A.inv) {
    const Func& F = A.P.funcs[(size_t)k.first];
    if (k.first == A.P.initFn || (!fn.empty() && F.name != fn)) continue;
    State s = joined(v);
    if (s.bot) continue;
    o += std::string(first ? "" : ",") + "{\"function\":" + jsonStr(F.name) + ",\"block\":" + std::to_string(k.second) + ",\"line\":" + std::to_string(F.blocks[(size_t)k.second].loc.line) + ",\"vars\":{";
    first = false;
    bool f2 = true;
    for (int b = 0; b < A.nv; b++) {
      if (!A.linVar(b) || A.P.var(b).owner != k.first || A.P.var(b).temp) continue;
      ObjP p = s.get(b);
      if (!p || p->alive == 0 || p->cells.size() != 1 || p->cells[0].v.k != Val::Int || p->cells[0].v.i.isBot()) continue;
      const Val& q = p->cells[0].v;
      o += std::string(f2 ? "" : ",") + jsonStr(A.P.var(b).name) + ":{\"lo\":\"" + str128(q.i.lo) + "\",\"hi\":\"" + str128(q.i.hi) + "\",\"undef\":" + (q.undef ? "true" : "false") + "}";
      f2 = false;
    }
    std::vector<std::string> cs;
    if (s.oct) { Octagon oc = *s.oct; oc.close(); octConstraints(A, k.first, oc, cs); }
    o += "},\"relations\":" + strList(cs) + "}";
  }
  return o + "]}\n";
}

}  // namespace ws
