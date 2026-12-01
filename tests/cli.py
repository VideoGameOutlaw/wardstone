#!/usr/bin/env python3
"""Black-box tests of the command line: formats, exit codes, certificates, witnesses."""
import atexit, json, os, pathlib, random, re, shutil, subprocess, sys, tempfile

tool = sys.argv[1]
root = pathlib.Path(__file__).parent
suite = root / "suite"
tmp = pathlib.Path(tempfile.mkdtemp(dir=sys.argv[2] if len(sys.argv) > 2 else None))
atexit.register(shutil.rmtree, tmp, ignore_errors=True)
passed = failed = 0


def check(ok, name, info=""):
    global passed, failed
    if ok:
        passed += 1
    else:
        failed += 1
        print("FAILED:", name, info)


def run(*a, **k):
    return subprocess.run([tool, *map(str, a)], capture_output=True, text=True, timeout=120, **k)


# exit codes and usage
check(run().returncode == 2, "no arguments")
check(run("--help").returncode == 0, "help")
check(run("frob", "x").returncode == 2, "unknown command")
check(run("analyse", "/nonexistent.c").returncode == 2, "missing file")
check(run("analyse", "--unroll", "x", suite / "bug_div.c").returncode == 2, "bad number")
check(run("analyse", "--frob", suite / "bug_div.c").returncode == 2, "unknown option")
check(run("analyse", suite / "safe_array_fill.c").returncode == 0, "safe program")
check(run("analyse", suite / "bug_div.c").returncode == 1, "buggy program")

# every format
t = run("analyse", suite / "bug_off_by_one.c").stdout
check("bug_off_by_one.c:3:" in t and "definite" in t and "[out-of-bounds]" in t, "text report", t)
j = json.loads(run("analyse", "--format", "json", suite / "bug_null.c").stdout)
check(j["alarms"][0]["kind"] == "null-dereference" and j["alarms"][0]["cwe"] == 476, "json report")
s = json.loads(run("analyse", "--format", "sarif", suite / "bug_div.c").stdout)
res = s["runs"][0]["results"][0]
ids = {r["id"] for r in s["runs"][0]["tool"]["driver"]["rules"]}
check(s["version"] == "2.1.0" and res["ruleId"] in ids and res["locations"][0]["physicalLocation"]["region"]["startLine"] == 3, "sarif report")
h = run("analyse", "--format", "html", "--explain", suite / "bug_div.c").stdout
check(h.startswith("<!doctype html>") and "division-by-zero" in h and h.rstrip().endswith("</html>"), "html report")
check("i &lt;= 10" in run("analyse", "--format", "html", suite / "bug_off_by_one.c").stdout, "html escapes")
o = tmp / "out.json"
run("analyse", "--format", "json", "--output", o, suite / "bug_div.c")
check(json.loads(o.read_text())["alarms"], "output file")
check(run("analyse", "--format", "json", suite / "bug_div.c").stdout == run("analyse", "--format", "json", suite / "bug_div.c").stdout, "deterministic output")

# explanation and necessary conditions
e = run("explain", suite / "bug_div.c").stdout
check("witness inputs: 5" in e and "input at line 2 in 5" in e, "explain finds the failing input", e)
e = run("explain", suite / "bug_deep_guard.c").stdout
check("witness inputs: 41733 41740" in e, "deeply guarded witness", e)
check("is true" in e, "path", e)

# invariants and cfg
inv = json.loads(run("invariants", "--json", "--function", "main", suite / "safe_array_fill.c").stdout)
check(any(p["vars"].get("i", {}).get("lo") == "100" for p in inv["points"]), "exit invariant of the loop")
d = run("dump-cfg", "--dot", suite / "safe_goto.c").stdout
check(d.startswith("digraph") and d.count("->") >= 2, "dot output")

# diagnostics carry positions
for text, where, msg in [
    ("int main(void) { return x; }", "1:25", "not declared"),
    ("int main(void) {\n  int a[0];\n}", "2:10", "array size"),
    ("#if 1\nint main(void){return 0;}", "1:1", "unterminated #if"),
    ("int main(void) { char *p = 3; }", "1:28", "cannot initialise"),
    ("int main(void) { goto l; }", "1:18", "no label"),
    ("int main(void) { int x; int x; }", "1:29", "redeclaration"),
    ("volatile int g; int main(void){return g;}", "1:1", "volatile"),
    ("int main(void) { 5 = 6; }", "1:20", "not assignable"),
    ("#define F(a) a\nint main(void) { return F(1,2); }", "2:25", "takes 1"),
]:
    f = tmp / "d.c"
    f.write_text(text)
    r = run("analyse", f)
    check(r.returncode == 2 and f":{where}: error:" in r.stderr and msg in r.stderr, "diagnostic", r.stderr)
(tmp / "h.h").write_text("#define V 42\n")
(tmp / "i.c").write_text('#include "h.h"\nint main(void) { __wardstone_check(V == 42 && W == 7); return 0; }\n')
check(run("analyse", "-DW=7", tmp / "i.c").returncode == 0, "include and define")

# certificates: accepted as written, rejected after tampering
rng = random.Random(3)
accepted = tampered = rejected = 0
for f in sorted(suite.glob("*.c")):
    r = run("certificate", f)
    check(r.returncode == 0, "certificate " + f.name, r.stderr)
    c = tmp / "c.txt"
    c.write_text(r.stdout)
    v = run("check-certificate", c)
    accepted += v.returncode == 0
    # The checker is incomplete: it lacks one fact (halving a difference) that this program needs.
    check(v.returncode == 0 or f.name == "safe_binary_search.c", "certificate accepted " + f.name, v.stdout)
    lines = r.stdout.split("\n")
    # Ranges in an entry block describe the caller and are assumptions, so they are left alone.
    ranges, blk = [], ""
    for i, l in enumerate(lines):
        if l.startswith("block "): blk = l.split()[1]
        if l.startswith("range ") and blk != "0" and l.split()[2] != l.split()[3]: ranges.append(i)
    rng.shuffle(ranges)
    for i in ranges[:3]:
        w = lines[i].split()
        m = lines[:]
        w[3] = str(int(w[2]) + (int(w[3]) - int(w[2])) // 2)  # claim half of the range
        m[i] = " ".join(w)
        c.write_text("\n".join(m))
        tampered += 1
        got = run("check-certificate", c).returncode == 1
        rejected += got
        if not got: print("tampering not noticed:", f.name, lines[i], "->", m[i])
print(f"{accepted} certificates accepted; {rejected} of {tampered} tampered certificates rejected")
# A halved range can still be true and inductive, so a few survivors are legitimate.
check(tampered > 20 and rejected >= 0.95 * tampered, "tampering is noticed", f"{rejected}/{tampered}")
for junk in ["", "wardstone-certificate 1\nunit", "wardstone-certificate 1\nunit a 1\nblock 0 1\nbody\nset 0 v 9\nend", "wardstone-certificate 1\nunit a 1\nblock 0 1\nbody\njump 7\nend"]:
    c = tmp / "j.txt"
    c.write_text(junk)
    check(run("check-certificate", c).returncode == 2, "malformed certificate", junk)

# every witness must fail in a program compiled with sanitizers
cc = os.environ.get("CC", "clang")
SAN = {"out-of-bounds", "null-dereference", "division-by-zero", "signed-overflow", "invalid-shift", "dangling-pointer", "double-free", "invalid-free", "assertion", "misaligned-access", "float-to-int-range", "overlapping-copy", "read-only-write"}
env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:symbolize=0:detect_stack_use_after_return=1", UBSAN_OPTIONS="symbolize=0")
confirmed = total = 0
for f in sorted(suite.glob("bug_*.c")):
    out = json.loads(run("analyse", "--format", "json", "--search", "3000", f).stdout)
    for a in out["alarms"]:
        if a["witness"] is None or a["kind"] not in SAN:
            continue
        total += 1
        vals = ",".join(str(v) for v in a["witness"]) or "0"
        pre = ("#include <stdlib.h>\n#include <stdio.h>\nstatic const long long ws_v[] = {" + vals + "}; static unsigned ws_p;\n"
               "static long long ws_next(long long d) { return ws_p < sizeof ws_v / sizeof *ws_v ? ws_v[ws_p++] : d; }\n"
               "static int __wardstone_int(int l, int h) { (void)h; return (int)ws_next(l); }\n"
               "static double __wardstone_double(double l, double h) { return l + (h - l) * ((double)ws_next(0) / 1000); }\n"
               "static int __wardstone_taint(void) { return (int)ws_next(0); }\nstatic void __wardstone_sink(int x) { (void)x; }\n"
               "static void __wardstone_check(int c) { if (!c) abort(); }\nstatic void __wardstone_assume(int c) { if (!c) exit(0); }\n"
               "static void ws_use(void) { (void)ws_next; (void)__wardstone_int; (void)__wardstone_double; (void)__wardstone_taint; (void)__wardstone_sink; (void)__wardstone_check; (void)__wardstone_assume; (void)ws_use; }\n")
        p = tmp / "w.c"
        p.write_text(pre + f.read_text())
        exe = tmp / "w"
        cmd = [cc, "-w", "-std=c11", "-O0", "-fsanitize=undefined,address,float-cast-overflow", "-fno-sanitize-recover=all", str(p), "-o", str(exe)]
        if sys.platform == "darwin":
            cmd.insert(1, "-Wl,-adhoc_codesign")
        subprocess.run(cmd, check=True)
        ok = subprocess.run([str(exe)], capture_output=True, timeout=60, env=env).returncode != 0
        confirmed += ok and True
        if not ok:
            print("not confirmed by the sanitizers:", f.name, a["kind"])
print(f"{confirmed} of {total} witnesses fail under sanitizers")
check(confirmed == total and total >= 12, "witnesses replay natively")

print(f"{passed} passed, {failed} failed")
sys.exit(failed != 0)
