#!/usr/bin/env python3
"""Makes the analyser unsound on purpose, in eight ways, and checks that fuzzing notices."""
import subprocess, sys

tool = sys.argv[1]
WHAT = {1: "interval addition drops its largest value", 2: "bitwise and halves its upper bound", 3: "integer conversion forgets wraparound",
        4: "the guard <= excludes equality", 5: "octagon constraints are one too tight", 6: "octagon join keeps only one side",
        7: "out-of-bounds checks always pass", 8: "polyhedral assignment adds a constraint"}
missed = 0
for k, text in WHAT.items():
    found = None
    for start in range(1, 4001, 250):
        r = subprocess.run([tool, "fuzz", "--plant", str(k), "--seed", str(start), "--count", "250"], capture_output=True, text=True, timeout=300)
        if r.returncode == 1:
            found = r.stdout.splitlines()[0]
            break
    print(f"{k}. {text}: " + (found or "NOT FOUND"))
    missed += found is None
r = subprocess.run([tool, "fuzz", "--seed", "1", "--count", "250"], capture_output=True, text=True)
print("no fault:", r.stdout.splitlines()[-1])
sys.exit(missed != 0 or r.returncode != 0)
