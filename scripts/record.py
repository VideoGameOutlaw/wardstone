#!/usr/bin/env python3
"""Records reports and reference results of the C++ tool for the web page and its tests."""
import json, pathlib, re, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
tool = sys.argv[1]


def out(*a, ok=(0, 1)):
    r = subprocess.run([tool, *map(str, a)], capture_output=True, text=True)
    if r.returncode not in ok:
        raise SystemExit(f"{a}: {r.stderr}")
    return r.stdout


picks = ["bug_deep_guard", "bug_uninit_array", "safe_symbolic_heap", "safe_bubble_sort", "bug_use_after_free", "bug_unterminated", "safe_binary_search", "bug_assert", "safe_struct_copy", "bug_scope"]
reports = []
for n in picks:
    f = root / "tests" / "suite" / (n + ".c")
    d = json.loads(out("explain", "--format", "json", f).replace(str(f), f.name))
    tmp = pathlib.Path(sys.argv[2]) / "cert.txt"
    tmp.write_text(out("certificate", f))
    cert = out("check-certificate", tmp).strip().splitlines()[-1]
    src = re.sub(r"\s*/\* (WS|FALSE): [a-z-]+ \*/", "", f.read_text())
    reports.append(dict(name=n + ".c", source=src, checks=d["checks"], proved=d["proved"], alarms=d["alarms"], certificate="Numeric " + cert + "."))
(root / "web" / "reports.json").write_text(json.dumps(reports, indent=1) + "\n")

# The same mini-language programs, analysed by the C++ tool in a comparable configuration.
progs = json.loads(subprocess.run(["node", "--experimental-strip-types", "--no-warnings", "-e",
    "import('./web/src/examples.ts').then(m => import('./web/tests/programs.ts').then(p => console.log(JSON.stringify([...m.EXAMPLES, ...p.PROGRAMS]))))"], cwd=root, capture_output=True, text=True, check=True).stdout)
ref = []
for p in progs:
    c = re.sub(r"\binput\(", "__wardstone_int(", p["text"])
    c = re.sub(r"\bassert\(", "__wardstone_check(", c)
    c = re.sub(r"\bassume\(", "__wardstone_assume(", c)
    # A final statement gives the end of the program its own block.
    f = pathlib.Path(sys.argv[2]) / "mini.c"
    f.write_text("int main(void) {" + c + "goto end;\nend: ;\nreturn 0; }\n")
    e = {"name": p["name"], "text": p["text"]}
    for dom, flags in (("interval", ["--no-octagons"]), ("octagon", [])):
        j = json.loads(out("invariants", "--json", "--function", "main", "--unroll", "0", "--widen-delay", "1", "--plain-intervals", "--no-thresholds", "--no-polyhedra", "--no-partition", "--no-symbolic", *flags, f))
        pts = [q for q in j["points"]]
        e[dom] = max(pts, key=lambda q: q["line"] * 1000 + q["block"] if q["line"] >= p["text"].count("\n") + 1 else -1)["vars"]
    ref.append(e)
(root / "web" / "tests" / "reference.json").write_text(json.dumps(ref, indent=1) + "\n")
print(len(reports), "reports,", len(ref), "reference programs")
