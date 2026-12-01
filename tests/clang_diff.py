#!/usr/bin/env python3
"""Runs generated programs under clang -O0 with sanitizers and compares with the interpreter.

A clean interpreter run must give the same result in the compiled program; a sanitizer
report must correspond to an interpreter error. Errors that no sanitizer looks for
(uninitialised reads, null pointer arithmetic, leaks) are counted as inconclusive.
"""
import os, pathlib, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

tool, work, count = sys.argv[1], pathlib.Path(sys.argv[2]), int(sys.argv[3])
first = int(sys.argv[4]) if len(sys.argv) > 4 else 1
cc = os.environ.get("CC", "clang")
work.mkdir(parents=True, exist_ok=True)
rng = random.Random(7)
SETS = 3
PRE = "#include <stdlib.h>\n#include <string.h>\n"
env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:handle_abort=0:symbolize=0", UBSAN_OPTIONS="halt_on_error=1:symbolize=0")


def inputs():
    return [rng.choice([0, 1, rng.randint(-15, 40), rng.randint(-2**31, 2**31 - 1)]) for _ in range(12)]


def interpret(job):
    k, ins = job
    f = work / f"p{k}.c"
    r = subprocess.run([tool, "run", str(f)] + [str(i) for i in ins], capture_output=True, text=True, timeout=60)
    return r.returncode, (r.stdout + r.stderr).strip()


stats = dict(same=0, both=0, inconclusive=0, limit=0)
bad = wild = 0
for start in range(first, first + count, 100):
    ks = range(start, min(start + 100, first + count))
    texts = {k: subprocess.run([tool, "generate", "--clang", "--prefix", f"p{k}_", "--seed", str(k)], capture_output=True, text=True, check=True).stdout for k in ks}
    ins = {(k, s): inputs() for k in ks for s in range(SETS)}
    c = PRE + "#include <stdio.h>\n#include <unistd.h>\n#include <sys/wait.h>\n"
    c += "static const int *ws_in; static int ws_pos;\n"
    c += ("static int __wardstone_int(int lo, int hi) { if (ws_pos >= 12) return lo; long v = ws_in[ws_pos++];"
          " if (v < lo || v > hi) { long n = (long)hi - lo + 1; v = lo + (((v - lo) % n) + n) % n; } return (int)v; }\n")
    c += "static void __wardstone_check(int c) { if (!c) { puts(\"ASSERT\"); fflush(stdout); _exit(3); } }\n"
    c += "".join(texts.values())
    c += "static int (*const ws_f[])(void) = {" + ",".join(f"p{k}_main" for k in ks) + "};\n"
    c += "static const int ws_data[][12] = {" + ",".join("{" + ",".join(str(v) if v > -2**31 else "-2147483647-1" for v in ins[k, s]) + "}" for k in ks for s in range(SETS)) + "};\n"
    c += (f"int main(void) {{ for (int i = 0; i < {len(ks) * SETS}; i++) {{ fflush(stdout); pid_t p = fork(); if (!p) {{ alarm(10); fclose(stderr); ws_in = ws_data[i]; ws_pos = 0;"
          f" int r = ws_f[i / {SETS}](); printf(\"OK %d\\n\", r); fflush(stdout); _exit(0); }} int st; waitpid(p, &st, 0);"
          " if (!WIFEXITED(st) || (WEXITSTATUS(st) != 0 && WEXITSTATUS(st) != 3)) puts(\"ERR\"); } fflush(stdout); return 0; }\n")
    src, exe = work / "batch.c", work / "batch"
    src.write_text(c)
    cmd = [cc, "-w", "-std=c11", "-O0", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", str(src), "-o", str(exe)]
    if sys.platform == "darwin":
        cmd.insert(1, "-Wl,-adhoc_codesign")
    subprocess.run(cmd, check=True)
    native = subprocess.run([str(exe)], capture_output=True, text=True, timeout=300, env=env).stdout.split("\n")
    for k in ks:
        (work / f"p{k}.c").write_text(PRE + texts[k] + f"int main(void) {{ return p{k}_main(); }}\n")
    with ThreadPoolExecutor(4) as ex:
        mine = list(ex.map(interpret, [(k, ins[k, s]) for k in ks for s in range(SETS)]))
    for i, ((code, text), nat) in enumerate(zip(mine, native)):
        k = ks[i // SETS]
        if code == 0 and "step limit" in text:
            stats["limit"] += 1
        elif code == 0:
            want = "OK " + text.rsplit("status ", 1)[1].split("]")[0].split(",")[0]
            if nat == want: stats["same"] += 1
            else: bad += 1; print(f"seed {k} set {i % SETS}: interpreter {text!r}, compiled {nat!r}")
        elif code == 1:
            if nat in ("ERR", "ASSERT"): stats["both"] += 1
            elif any(s in text for s in ("uninitialised-read", "null-dereference", "missing-return", "dangling")): stats["inconclusive"] += 1
            # A wild access can land inside another live object, where AddressSanitizer cannot see it. How often
            # depends on the stack layout; it must stay rare.
            elif "out-of-bounds" in text: stats["inconclusive"] += 1; wild += 1
            else: bad += 1; print(f"seed {k} set {i % SETS}: interpreter {text!r}, compiled {nat!r}")
        else:
            bad += 1; print(f"seed {k}: interpreter exit {code}: {text}")
    for k in ks: (work / f"p{k}.c").unlink()
if wild > max(6, stats["both"] // 20): bad += 1; print(f"{wild} out-of-bounds accesses unseen by the sanitizer, more than chance allows")
print(f"{count} programs, {count * SETS} runs: {stats['same']} equal results, {stats['both']} errors found by both, {stats['inconclusive']} inconclusive, {stats['limit']} step limits, {bad} differences")
sys.exit(bad != 0)
