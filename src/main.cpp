// Command line.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include "cert.hpp"
#include "fuzz.hpp"
#include "fuzzgen.hpp"
#include "report.hpp"
#include "search.hpp"
#include "soundness.hpp"

using namespace ws;

static const char* usage =
  "usage: wardstone COMMAND [options] FILE.c\n"
  "  analyse FILE            report alarms (--format text|json|sarif|html, --search N, --explain)\n"
  "  explain FILE            as analyse --explain --search 2000, optionally --line N\n"
  "  invariants FILE         print the invariant of every block (--function F, --json)\n"
  "  certificate FILE        write a certificate of the numeric fragment\n"
  "  check-certificate FILE  verify a certificate with the independent checker\n"
  "  run FILE [INPUTS...]    execute in the concrete interpreter\n"
  "  dump-cfg FILE           print the control-flow graph (--dot)\n"
  "  fuzz                    soundness campaign (--seed S --count N --runs R --plant BUG)\n"
  "  generate                print a random program (--seed S, --lines N, --clang, --prefix P)\n"
  "options: -I DIR -D NAME[=V] --entry F --unroll N --widen-delay N --narrow N --no-octagons --no-polyhedra\n"
  "         --plain-intervals --no-thresholds --no-partition --no-symbolic --malloc-never-fails --no-leaks --output FILE\n"
  "exit status: 0 no alarms, 1 alarms, 2 bad input or usage\n";

int main(int argc, char** argv) {
  if (argc < 2) { fputs(usage, stderr); return 2; }
  std::string cmd = argv[1], file, format = "text", fn, output, prefix;
  FrontOptions fo;
  Options op;
  bool explain = false, json = false, dot = false, clang = false;
  long search = 0, line = 0, seed = 1, count = 200, runs = 8, lines = 0;
  std::vector<i128> inputs;
  auto die = [&](const std::string& m) { fprintf(stderr, "wardstone: %s\n", m.c_str()); exit(2); };
  if (cmd == "--help" || cmd == "-h" || cmd == "help") { fputs(usage, stdout); return 0; }
  auto num = [&](const char* s) {
    char* e;
    long v = strtol(s, &e, 10);
    if (*e || !*s || v < 0 || v > 1000000000000L) die(std::string("bad number '") + s + "'");
    return v;
  };
  for (int i = 2; i < argc; i++) {
    std::string a = argv[i];
    auto arg = [&]() -> const char* { if (i + 1 >= argc) die(a + " needs a value"); return argv[++i]; };
    if (a == "--format") format = arg();
    else if (a == "--function") fn = arg();
    else if (a == "--output" || a == "-o") output = arg();
    else if (a == "--entry") op.entry = arg();
    else if (a == "--search") search = num(arg());
    else if (a == "--line") line = num(arg());
    else if (a == "--seed") seed = num(arg());
    else if (a == "--count") count = num(arg());
    else if (a == "--runs") runs = num(arg());
    else if (a == "--lines") lines = num(arg());
    else if (a == "--plant") plantedBug = (int)num(arg());
    else if (a == "--prefix") prefix = arg();
    else if (a == "--clang") clang = true;
    else if (a == "--unroll") op.unroll = (int)num(arg());
    else if (a == "--widen-delay") op.widenDelay = (int)num(arg());
    else if (a == "--narrow") op.narrow = (int)num(arg());
    else if (a == "--explain") explain = true;
    else if (a == "--json") json = true;
    else if (a == "--dot") dot = true;
    else if (a == "--plain-intervals") plainIntervals = true;
    else if (a == "--no-octagons") op.octagons = false;
    else if (a == "--no-polyhedra") op.polyhedra = false;
    else if (a == "--no-thresholds") op.thresholds = false;
    else if (a == "--no-partition") op.partition = false;
    else if (a == "--no-symbolic") op.symbolic = false;
    else if (a == "--malloc-never-fails") op.mallocMayFail = false;
    else if (a == "--no-leaks") op.leaks = false;
    else if (a == "-I") fo.includeDirs.push_back(arg());
    else if (a.compare(0, 2, "-I") == 0) fo.includeDirs.push_back(a.substr(2));
    else if (a == "-D" || a.compare(0, 2, "-D") == 0) {
      std::string d = a == "-D" ? arg() : a.substr(2);
      size_t q = d.find('=');
      fo.defines.push_back(q == std::string::npos ? std::make_pair(d, std::string("1")) : std::make_pair(d.substr(0, q), d.substr(q + 1)));
    } else if (cmd == "run" && !file.empty()) {
      char* e;
      long long v = strtoll(a.c_str(), &e, 10);
      if (*e) die("bad input '" + a + "'");
      inputs.push_back(v);
    } else if (a.size() > 1 && a[0] == '-') die("unknown option " + a);
    else if (file.empty()) file = a;
    else die("more than one input file");
  }
  FILE* out = stdout;
  auto put = [&](const std::string& s) {
    if (!output.empty() && out == stdout) { out = fopen(output.c_str(), "wb"); if (!out) { out = stdout; die("cannot write " + output); } }
    fwrite(s.data(), 1, s.size(), out);
  };
  auto finish = [&](int rc) { if (out != stdout && fclose(out) != 0) return 2; return fflush(stdout) ? 2 : rc; };
  try {
    if (cmd == "generate") {
      GenOptions g;
      g.forClang = clang;
      g.prefix = prefix;
      put(lines ? generateLarge((u64)seed, (int)lines) : generate((u64)seed, g));
      return finish(0);
    }
    if (cmd == "fuzz") return finish(fuzzCampaign((u64)seed, (size_t)count, (size_t)runs));
    static const std::set<std::string> known{"analyse", "analyze", "explain", "invariants", "certificate", "check-certificate", "run", "dump-cfg"};
    if (!known.count(cmd)) die("unknown command '" + cmd + "'");
    if (file.empty()) die("no input file");
    bool ok;
    std::string text = readFile(file, ok);
    if (!ok) die("cannot read " + file);
    if (cmd == "check-certificate") {
      std::string rep;
      int rc = checkCertificate(text, rep);
      put(rep);
      return finish(rc);
    }
    std::unique_ptr<Unit> unit;
    Program P;
    try {
      P = lowerUnit(parseUnit(file, text, fo));
    } catch (CompileError& e) {
      fprintf(stderr, "%s:%d:%d: error: %s\n", file.c_str(), e.loc.line, e.loc.col, e.what());
      return 2;
    }
    if (cmd == "dump-cfg") { put(dumpCfg(P, dot)); return finish(0); }
    if (cmd == "run") {
      if (P.mainFn < 0) die("no main function");
      Interp I(P);
      I.inputs = inputs;
      RunEnd e = I.run();
      put(I.out);
      if (e == RunEnd::Error) { put(P.locStr(I.err.loc) + ": error: " + akText(I.err.kind) + " [" + akName(I.err.kind) + "]" + (I.err.detail.empty() ? "" : ": " + I.err.detail) + "\n"); return finish(1); }
      static const char* ends[] = {"returned", "exited", "aborted", "error", "step limit reached", "assumption not met", "unsupported operation"};
      put(std::string("[") + ends[(int)e] + ", status " + str128(I.exitCode) + (I.err.kind == AK::Leak ? ", memory still allocated" : "") + "]\n");
      return finish(0);
    }
    if (cmd == "certificate") {
      // Certificates need one invariant per block, so partitioning is off.
      op.unroll = 0;
      op.partition = false;
      op.polyhedra = op.symbolic = false;
      plainIntervals = true;
      Abs A(P, op);
      A.run();
      put(writeCertificate(A));
      return finish(0);
    }
    Abs A(P, op);
    A.run();
    if (cmd == "invariants") { put(json ? invariantsJson(A, fn) : invariantsText(A, fn)); return finish(0); }
    if (cmd == "explain") { explain = true; if (!search) search = 2000; }
    if (explain) for (auto& [k, a] : A.alarms) { if (line && a.loc.line != line) continue; explainPath(A, a); necessaryConditions(A, a); }
    if (search) searchWitnesses(A, (size_t)search, (u64)seed);
    if (line) { for (auto it = A.alarms.begin(); it != A.alarms.end();) it = it->second.loc.line != line ? A.alarms.erase(it) : std::next(it); }
    if (format == "text") put(reportText(A, explain));
    else if (format == "json") put(reportJson(A));
    else if (format == "sarif") put(reportSarif(A));
    else if (format == "html") put(reportHtml(A));
    else die("unknown format '" + format + "'");
    return finish(summarise(A).alarms ? 1 : 0);
  } catch (CompileError& e) {
    fprintf(stderr, "%s: error: %s\n", file.c_str(), e.what());
    return 2;
  } catch (std::exception& e) {
    fprintf(stderr, "wardstone: internal error: %s\n", e.what());
    return 2;
  }
}
