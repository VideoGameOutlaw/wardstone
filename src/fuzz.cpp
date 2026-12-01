#include "fuzz.hpp"

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <pthread.h>
#include "fuzzgen.hpp"
#include "search.hpp"
#include "soundness.hpp"

namespace ws {

namespace {
struct One {
  SoundReport r;
  size_t alarms = 0, checks = 0, proved = 0, confirmed = 0, definite = 0;
  std::string error;
};

One fuzzOne(u64 seed, size_t runs) {
  One o;
  try {
    Rng r(seed + 77);
    GenOptions g;
    g.size = 6 + r.below(12);
    g.risk = r.below(4) * 6;
    Options op;
    // Every precision setting must be sound, so vary them.
    if (r.chance(50)) { op.unroll = r.below(2); op.widenDelay = r.below(3); op.narrow = r.below(3); }
    if (r.chance(15)) op.octagons = false;
    if (r.chance(15)) op.polyhedra = false;
    if (r.chance(15)) op.thresholds = false;
    if (r.chance(15)) op.partition = false;
    if (r.chance(10)) op.maxContexts = 1;
    if (r.chance(10)) op.cacheSize = 1;
    std::string text = generate(seed, g);
    if (getenv("WARDSTONE_DUMP")) fputs(text.c_str(), stderr);
    Program P = lowerUnit(parseUnit("fuzz.c", text, {}));
    Abs A(P, op);
    A.run();
    if (r.chance(50)) for (auto& [k, a] : A.alarms) necessaryConditions(A, a);
    o.alarms = A.alarms.size();
    for (auto& [k, a] : A.alarms) o.definite += a.definite;
    for (auto& [k, c] : A.checks) { o.checks++; o.proved += c.status == 1; }
    for (size_t t = 0; t < runs && o.r.violations.empty(); t++) {
      std::vector<i128> in;
      for (int q = 0; q < 12; q++) in.push_back(t == 0 ? 0 : r.chance(50) ? r.below(40) - 15 : (i128)(i64)r.next());
      std::vector<int> mf;
      if (t % 4 == 3) mf = {r.below(3)};
      checkRun(A, in, mf, o.r);
    }
  } catch (CompileError& e) {
    o.error = "line " + std::to_string(e.loc.line) + ": " + e.what();
  } catch (std::exception& e) {
    o.error = e.what();
  }
  return o;
}
struct Job {
  std::vector<One>& res;
  u64 seed;
  size_t runs;
  std::atomic<size_t> next;
};
void* work(void* p) {
  Job& j = *(Job*)p;
  for (size_t k; (k = j.next++) < j.res.size();) j.res[k] = fuzzOne(j.seed + k, j.runs);
  return nullptr;
}
}  // namespace

int fuzzCampaign(u64 seed, size_t count, size_t runs) {
  std::vector<One> res(count);
  Job job{res, seed, runs, {0}};
  // Analysis and interpretation recurse with the analysed program, so the default
  // thread stack (512 KiB on macOS) is too small.
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, (size_t)256 << 20);
  pthread_t ts[4];
  int started = 0;
  while (started < 4 && pthread_create(&ts[started], &attr, work, &job) == 0) started++;
  pthread_attr_destroy(&attr);
  if (!started) work(&job);
  for (int t = 0; t < started; t++) pthread_join(ts[t], nullptr);
  size_t bad = 0, total = 0, blocks = 0, errors = 0, covered = 0, alarms = 0, checks = 0, proved = 0, definite = 0;
  for (size_t k = 0; k < count; k++) {
    const One& o = res[k];
    if (!o.error.empty()) { bad++; printf("seed %llu: %s\n", (unsigned long long)(seed + k), o.error.c_str()); }
    for (auto& v : o.r.violations) { bad++; printf("seed %llu: %s\n", (unsigned long long)(seed + k), v.c_str()); }
    total += o.r.runs; blocks += o.r.blocks; errors += o.r.errors; covered += o.r.covered;
    alarms += o.alarms; checks += o.checks; proved += o.proved; definite += o.definite;
  }
  printf("%zu programs, %zu runs, %zu block states compared, %zu runs ended in an error, %zu covered by an alarm\n", count, total, blocks, errors, covered);
  printf("%zu checks, %zu proved, %zu alarms (%zu definite), %zu violations\n", checks, proved, alarms, definite, bad);
  return bad ? 1 : 0;
}

}  // namespace ws
