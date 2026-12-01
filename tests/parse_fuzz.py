#!/usr/bin/env python3
"""Mutated sources must be rejected or analysed, never crash. Use a sanitizer build."""
import atexit, pathlib, random, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

tool, count = sys.argv[1], int(sys.argv[2])
seeds = [f.read_text() for f in sorted((pathlib.Path(__file__).parent / "suite").glob("*.c"))]
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 21)
WORDS = ["{", "}", "(", ")", ";", "*", "&", "[", "]", "int", "struct", "union", "#define X X(", "#if", "##", "case 1:", "goto a;", "0x7fffffffffffffff", "''", '"', "/*", "=", "...", "sizeof", "enum", "1e999", "->", "a:", "%", "/0", "<<99", "typedef", "extern", "const", "-1", "break;", "?", ":"]


def mutate(s):
    for _ in range(rng.choice([1, 1, 1, 2, 4])):
        p = rng.randrange(len(s) + 1)
        k = rng.randrange(6)
        if k == 0: s = s[:p] + s[p + rng.randint(1, 12):]
        elif k == 1: s = s[:p] + rng.choice(WORDS) + s[p:]
        elif k == 2: q = rng.randrange(len(s) + 1); s = s[:p] + s[q:q + rng.randint(1, 60)] + s[p:]
        elif k == 3: s = s[:p] + chr(rng.randrange(1, 127)) + s[p + 1:]
        elif k == 4: o = rng.choice(seeds); q = rng.randrange(len(o)); s = s[:p] + o[q:q + rng.randint(5, 120)] + s[p:]
        else: s = s[:p] + rng.choice(["(", "{", "[", "*", "!", "-"]) * rng.choice([2, 300]) + s[p:]
    return s


tmp = pathlib.Path(tempfile.mkdtemp())
atexit.register(shutil.rmtree, tmp, ignore_errors=True)


def one(job):
    k, text = job
    f = tmp / f"{k}.c"
    f.write_text(text)
    try:
        r = subprocess.run([tool, "explain", "--search", "20", str(f)], capture_output=True, text=True, errors="replace", timeout=100)
        bad = r.returncode not in (0, 1, 2) or "runtime error" in r.stderr or "Sanitizer" in r.stderr or "internal error" in r.stderr
        msg = r.stderr[:600]
        rc = r.returncode
    except subprocess.TimeoutExpired:
        bad, msg, rc = True, "timeout", -1
    f.unlink()
    return bad, rc, text, msg


jobs = [(k, mutate(rng.choice(seeds))) for k in range(count)]
bad = accepted = 0
with ThreadPoolExecutor(4) as ex:
    for b, rc, text, msg in ex.map(one, jobs):
        accepted += rc in (0, 1)
        if b:
            bad += 1
            if bad <= 3: print("exit", rc, msg, "\n--- input:\n" + text[:1500])
print(f"{count} mutated sources, {accepted} still analysable, {bad} crashes")
sys.exit(bad != 0)
