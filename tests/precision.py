#!/usr/bin/env python3
"""How many alarms on generated programs are real? Unwitnessed alarms bound the false ones from above."""
import atexit, json, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

tool, count = sys.argv[1], int(sys.argv[2])
tmp = pathlib.Path(tempfile.mkdtemp())
atexit.register(shutil.rmtree, tmp, ignore_errors=True)


def one(seed):
    f = tmp / f"{seed}.c"
    f.write_text(subprocess.run([tool, "generate", "--seed", str(seed)], capture_output=True, text=True, check=True).stdout)
    r = subprocess.run([tool, "analyse", "--format", "json", "--search", "4000", str(f)], capture_output=True, text=True, timeout=100)
    f.unlink()
    return json.loads(r.stdout)


with ThreadPoolExecutor(4) as ex:
    res = list(ex.map(one, range(1, count + 1)))
al = [a for d in res for a in d["alarms"] if a["verdict"] != "note"]
hit = [a for a in al if a["witness"] is not None]
deff = [a for a in al if a["verdict"] == "definite"]
kinds = {}
for a in al:
    k = kinds.setdefault(a["kind"], [0, 0])
    k[0] += 1
    k[1] += a["witness"] is not None
print(f"{count} programs, {sum(d['checks'] for d in res)} checks, {sum(d['proved'] for d in res)} proved, {len(al)} alarms, {len(hit)} reproduced concretely, {len(deff)} called definite")
for k, (n, w) in sorted(kinds.items(), key=lambda x: -x[1][0]):
    print(f"  {k}: {n} alarms, {w} reproduced")
bad = [a for a in deff if a["witness"] is None]
print(f"{len(bad)} definite alarms without a witness (earlier errors stop the run, or the search missed them)")
