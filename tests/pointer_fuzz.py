#!/usr/bin/env python3
"""Programs built around helper functions that allocate, copy, free and return pointers.

A second, independent generator: each program is analysed, then run on random inputs, and every
run that ends in an error must have an alarm of that kind at that place.
usage: pointer_fuzz.py TOOL [count] [seed]
"""
import atexit, pathlib, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

tool = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
first = int(sys.argv[3]) if len(sys.argv) > 3 else 1
tmp = pathlib.Path(tempfile.mkdtemp())
atexit.register(shutil.rmtree, tmp, ignore_errors=True)

HEAD = """#include <stdlib.h>
#include <string.h>
struct N { int v; struct N *n; short a[3]; char c; };
typedef struct N *(*Maker)(int);
int g; int ga[6]; int *gp; struct N *gn; struct N gs; static char gb[8];"""


def maker(r, name):
    s = [f"struct N *{name}(int x) {{", "struct N *p = malloc(sizeof *p);"]
    if r.random() < 0.8:
        s.append(r.choice(["if (!p) exit(0);", "if (!p) return 0;"]))
    s += [f for f in ("p->v = x;", "p->n = 0;", "p->a[0] = 1;", "p->a[1] = 2; p->a[2] = 3;", "p->c = (char)x;") if r.random() < 0.75]
    s += [f for f, w in (("p->n = gn;", 0.3), ("gn = p;", 0.3), ("if (x > 2) g++;", 0.15)) if r.random() < w]
    return s + ["return p;", "}"]


def helpers(r):
    c = r.choice
    return maker(r, "mk0") + maker(r, "mk1") + [
        "int *arr(int n) {", c(["int *p = malloc(n * sizeof *p);", "int *p = calloc(n, sizeof *p);"]), "if (!p) exit(0);",
        c(["for (int i = 0; i < n; i++) p[i] = i;", "for (int i = 0; i < n - 1; i++) p[i] = i;", "", "p[0] = 0;"]), "return p;", "}",
        "struct N *wrap(int x) {", c(["struct N *a = mk0(x); struct N *b = mk0(x + 1);", "struct N *a = mk1(x); struct N *b = mk0(0);"]),
        c(["free(b);", "if (a) a->n = b;", "gn = b;", "free(a); a = b;"]), "return a;", "}",
        "void rel(struct N *p) {", c(["free(p);", "if (p) free(p->n);", "if (p) { struct N *q = p->n; p->n = 0; free(q); }", "gn = 0; free(p);"]), "}",
        "void cp(struct N *d, struct N *s) {", c(["*d = *s;", "memcpy(d, s, sizeof *d);", "d->v = s->v;", "memmove(d, s, 8);", "{ struct N t; t.v = s->v; *d = t; }"]), "}",
        "struct N byval(struct N s, int x) {", "s.v = x;", "s.a[x & 3] = (short)x;", "return s;", "}",
        "int *pick(int *a, int *b, int x) {", c(["return x > 0 ? a : b;", "gp = a; return b;", "if (x == 2) return 0; return a;", "int t = x; if (x > 5) return &t; return a;"]), "}",
        "void set(int **p, int *v) {", c(["*p = v;", "if (*p) *p = v;", "**p = 3;", "*p = gp;"]), "}",
        "int rec(int n, int *p) {", "int x = n;", c(["int *q = p ? p : &x;", "int *q = &x;"]),
        c(["if (n > 0) return rec(n - 1, &x) + *q;", "if (n > 0) *q += rec(n - 1, q);", "if (n == 1) gp = &x; if (n > 0) rec(n - 1, p);",
           "if (n > 0) { struct N *z = mk0(n); int k = rec(n - 1, &x); if (z) k += z->v; return k; }"]), "return x;", "}",
        "void fill(int *p, int n) {", c(["for (int i = 0; i < n; i++) p[i] = i;", "for (int i = n - 1; i >= 0; i--) p[i] = 0;", "int t[2]; memcpy(p, t, sizeof t);",
                                         "memset(p, 0, n * sizeof *p);", "int t[6]; t[0] = 1; for (int i = 0; i < n; i++) if (i < 1) p[i] = t[i];"]), "}"]


def statement(r, depth, names):
    c = r.choice
    num = lambda: str(r.randint(0, 3))
    val = lambda: c(["x0", "x1", "x2", str(r.randint(0, 4)), "g", "x0 + 1"])
    p, p2, q, s, a = f"p{r.randrange(3)}", f"p{r.randrange(3)}", c(["q0", "q1", "gp"]), c(["s0", "s1", "gs"]), c(["la", "lb", "ga"])
    h, h2 = r.sample(["h0", "h1"], 2)
    simple = [
        f"{p} = {c(['mk0', 'mk1', 'wrap', 'f'])}({val()});", f"{p} = {c(['mk0', 'wrap'])}({val()});", f"f = {c(['mk0', 'mk1', 'wrap'])};", f"{p} = {p2};",
        f"if ({p}) {p}->v = {val()};", f"if ({p}) x0 = {p}->v & 7;", f"if ({p}) {p} = {p}->n;", f"rel({p});{c(['', f' {p} = 0;'])}", f"if ({p} && {p2}) cp({p}, {p2});",
        f"cp(&{s}, &{c(['s0', 's1', 'gs'])});", f"{s} = byval({c(['s0', 's1', 'gs'])}, {val()});", f"{q} = pick(&x0, &g, {val()});", f"set(&{q}, {c(['&x1', '&g', 'ga + 2', 'la', '0'])});",
        f"if ({q}) *{q} = {val()};", f"if ({q}) x1 = *{q} & 15;", f"x2 = rec({num()}, {c(['0', '&x0', 'q0'])}) & 7;", f"fill({a}, {c(['5', '6', 'x0', '4'])});", f"x0 = {a}[{val()}] & 3;",
        f"for (int i = 0; i < {c(['5', 'x0', 'x1'])}; i++) {a}[i] = i;", f"if ({p}) x1 = {p}->a[{val()}];", f"{a}[{val()}] = {val()};", f"x1 = 10 / ({val()} - {num()});",
        f"{h} = arr({c(['2', '3', 'x0 + 4', '6'])});", f"{h} = arr(2); {h2} = arr(6);", f"if ({h}) {h}[{val()}] = {val()};", f"if ({h}) x0 = {h}[{val()}] & 3;", f"free({h});" + c([f" {h} = 0;", f" {h} = 0;", ""]),
        f"if ({h}) {{ int *t = realloc({h}, {c(['8', '40', '4 * (x0 + 3)'])}); if (t) {h} = t; }}", f"gp = {c(['&x2', 'ga', h, 'q0', '&s0.v', 'la + 1'])};", f"if ({p}) {p}->n = {c([p2, 'gn', '0'])};",
        f"{{ struct N t = s0; t.v = {val()}; gn = {c(['&t', '&s0', 'gn'])}; }}", "if (gn) x0 = gn->v & 3;", f"{s}.a[{val()}] = (short)({val()});", f"x1 = {s}.v & 7;", f"cb[{val()}] = {c(['122', '0'])};",
        "x0 = (int)strlen(cb) & 7;", f"strncpy(cb, gb, {c(['3', '8', 'x0'])});", f"memcpy({c(['cb', 'gb'])}, {c(['la', 'lb', 'ga', '&x1'])}, {c(['4', '8', '2'])});", "if (q0) q0++;",
        f"if ({p} && {p}->n) {p}->n->v = 1;", f"memset(&{s}, 0, sizeof gs);", f"x2 = {val()};", "x2 = 12 / (x0 + 1);"]
    k = r.randrange(len(simple) + 8)
    if k < len(simple):
        return [simple[k]]
    if depth == 0:
        return [f"x2 = {val()};"]
    names[0] += 1
    i = f"j{names[0]}"
    open_ = c([f"if ({val()} > {num()}) {{", f"for (int {i} = 0; {i} < {c(['2', '3', 'x0', '8'])}; {i}++) {{", "while (x2-- > 0) {", "{"])
    return [open_] + [l for _ in range(r.randint(1, 3)) for l in statement(r, depth - 1, names)] + ["}"]


def program(r):
    out = HEAD.split("\n") + helpers(r) + ["int main(void) {"]
    out += [f"int x{i} = __wardstone_int({r.randint(-2, 0)}, {r.randint(1, 6)}); struct N *p{i} = 0;" for i in range(3)]
    out += ['int *q0 = &g; int *q1 = 0; int la[5]; int lb[70]; struct N s0 = {0}, s1; char cb[8] = "ab"; Maker f = mk0; int *h0 = 0, *h1 = 0;']
    names = [0]
    for _ in range(r.randint(5, 22)):
        out += statement(r, 2, names)
    return "\n".join(out + ["return x0 & 1;", "}", ""])


def one(seed):
    r = random.Random(seed)
    f = tmp / f"{seed}.c"
    f.write_text(program(r))
    a = subprocess.run([tool, "analyse", str(f)], capture_output=True, text=True, timeout=300)
    if a.returncode not in (0, 1):
        return 0, [f"seed {seed}: analysis failed: {a.stderr.strip()[:200]}"]
    places = set(re.findall(r"^[^\s:]+:(\d+):(\d+): (?:possible|definite|witnessed)[^\n]*?\[([\w-]+)\]", a.stdout, re.M))
    errors, bad = 0, []
    for _ in range(6):
        inputs = [str(r.randint(-2, 6)) for _ in range(r.choice([3, 3, 6]))]
        o = subprocess.run([tool, "run", str(f), *inputs], capture_output=True, text=True, timeout=60)
        m = re.search(r"^[^\s:]+:(\d+):(\d+): error: [^\n]*?\[([\w-]+)\]", o.stdout, re.M)
        if m:
            errors += 1
            if m.groups() not in places:
                bad.append(f"seed {seed}: no alarm for {m.group(0)} with inputs {' '.join(inputs)}")
    f.unlink()
    return errors, bad


with ThreadPoolExecutor(2) as ex:
    results = list(ex.map(one, range(first, first + count)))
bad = [b for _, bs in results for b in bs]
print("\n".join(bad[:10]))
print(f"{count} programs, {6 * count} runs, {sum(e for e, _ in results)} ended in an error, {len(bad)} not covered by an alarm")
sys.exit(bool(bad))
