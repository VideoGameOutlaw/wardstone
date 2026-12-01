#!/usr/bin/env python3
"""Precision and recall on the hand-written suite.

Every expected alarm is annotated on its line: WS: kind for a real error, FALSE: kind for
a known false alarm. The run fails on any difference, so both directions are pinned.
"""
import json, pathlib, re, subprocess, sys

tool = sys.argv[1]
here = pathlib.Path(__file__).parent / "suite"
bad = real = false = clean = safe = witnessed = definite = checks = proved = 0
for f in sorted(here.glob("*.c")):
    want, known = set(), set()
    for n, line in enumerate(f.read_text().splitlines(), 1):
        want |= {(n, k) for k in re.findall(r"WS: ([a-z-]+)", line)}
        known |= {(n, k) for k in re.findall(r"FALSE: ([a-z-]+)", line)}
    r = subprocess.run([tool, "analyse", "--format", "json", "--search", "3000", str(f)], capture_output=True, text=True, timeout=60)
    if r.returncode not in (0, 1):
        print(f.name, "failed:", r.stderr.strip()); bad += 1; continue
    out = json.loads(r.stdout)
    got = {(a["line"], a["kind"]) for a in out["alarms"] if a["verdict"] != "note"}
    checks += out["checks"]; proved += out["proved"]
    if got != want | known:
        print(f.name, "missing", sorted((want | known) - got), "extra", sorted(got - want - known)); bad += 1
    for a in out["alarms"]:
        if (a["line"], a["kind"]) in known and a["verdict"] != "possible":
            print(f.name, "claims a false alarm is real"); bad += 1
        definite += a["verdict"] == "definite"; witnessed += a["verdict"] == "witnessed" or (a["verdict"] == "definite" and a["witness"] is not None)
    real += len(want); false += len(known)
    if f.name.startswith("safe_"):
        safe += 1; clean += not got
print(f"{safe} safe programs, {clean} without alarms; {real} seeded errors all reported, {definite} definite, {witnessed} with a concrete witness; "
      f"{false} known false alarms; {proved}/{checks} checks proved")
sys.exit(bad != 0)
