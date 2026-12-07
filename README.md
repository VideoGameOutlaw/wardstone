# Wardstone

[Open the live demo](https://videogameoutlaw.github.io/wardstone/)

Wardstone is a static analyser for a subset of C11 that uses abstract interpretation to prove the absence of run-time errors and reports every place where it cannot.

![A loop head during widening: the plan of the program, sampled states, and the octagon that encloses them](docs/hero.svg)

> Built by Claude Opus 5.5, published as an experiment.

## What is here

- A C front end: preprocessor, lexer, parser, type checker, and lowering to a control-flow graph, with no dependency on an existing compiler.
- An abstract interpreter over intervals, congruences, known bits, floating-point intervals, octagons and small polyhedra, with a field-sensitive memory model, heap recency and context-sensitive calls.
- Checks for out-of-bounds access, null and dangling pointers, use after free, double and invalid free, uninitialised reads, division by zero, signed overflow, invalid shifts, misaligned access, writes to literals, float overflow and NaN, float-to-int range, pointer comparison, overlapping copies, bad calls, missing returns, leaks, assertions, unsequenced side effects, taint, unreachable code and loops without an exit.
- A byte-accurate concrete interpreter, used to find inputs that really trigger an alarm and to test the analyser.
- Certificates for the numeric part of a result, and a separate checker for them.
- A page with a small analyser in TypeScript that shows the iteration step by step.

The analyser and checker are C++20 and use only the standard library.

## Run it

```sh
cmake -B build && cmake --build build -j 4
build/wardstone analyse tests/suite/bug_deep_guard.c --search 3000 --explain
```

The guard in this file needs two exact inputs. `--explain` computes the necessary conditions of the alarm, and the search uses them to find the witness (`41733 41740`); with `--search 3000` alone the alarm is still reported, as possible, with 0 witnessed.

Without CMake: `scripts/build.sh build`.

| Command | Purpose |
|---|---|
| `analyse FILE` | Report alarms. `--format text\|json\|sarif\|html`, `--search N` to look for witnesses, `--explain` to add path and necessary conditions (which also guide the search) |
| `explain FILE` | Path, values, necessary conditions and witness of each alarm; `--line N` |
| `invariants FILE` | The invariant of every block; `--function F`, `--json` |
| `certificate FILE`, `check-certificate FILE` | Write and verify a certificate |
| `run FILE [INPUTS...]` | Execute in the concrete interpreter |
| `dump-cfg FILE` | The control-flow graph; `--dot` |
| `fuzz` | Soundness campaign; `--seed`, `--count`, `--plant BUG` |
| `generate` | Print a random program |

Exit status is 0 without alarms, 1 with alarms, 2 for bad input. Programs describe their inputs with `__wardstone_int(lo, hi)`, `__wardstone_long` and `__wardstone_double`, and may use `__wardstone_check`, `__wardstone_assume`, `//@ assert e;` and `//@ assume e;`.

## How it works

Each block of the control-flow graph gets an abstract state that encloses all concrete states seen there. Loops are unrolled a little, then iterated with widening until nothing new arrives, then narrowed; a narrowed result is kept only if it is verified to be stable. Octagons carry relations between variables, and two ghost dimensions make them useful for memory: the initialised prefix of an array and the element count of a heap block. An alarm is called definite only when every execution is known to reach it and every state there fails. [docs/theory.md](docs/theory.md) describes the domains, the memory model, the iteration strategy and the certificate format in detail.

## Testing

```sh
ctest --test-dir build --output-on-failure
python3 tests/clang_diff.py build/wardstone build/diff 300
cd web && npm ci && npm run build && npm test
```

- **Soundness fuzzing.** Random programs are analysed under varying settings and run in the interpreter. At block entries the full concrete state (every variable, heap object, octagon with its ghosts, and polyhedron) must lie inside a recorded abstract state, every error must have an alarm of the same kind at the same place, definite alarms must not survive a clean run, and inputs of failing runs must satisfy the necessary conditions. `WARDSTONE_DUMP=1` prints the generated programs.
- **Planted faults.** `tests/planted.py` breaks the analyser in eight ways; the campaign finds each one.
- **Compiler comparison.** `tests/clang_diff.py` compiles generated programs with `clang -O0 -fsanitize=undefined,address` and compares results and errors with the interpreter.
- **Transfer functions.** `tests/unit.cpp` compares every integer operation with enumeration at four bits and floating-point operations with sampling; `tests/oracle.py` checks octagons by enumeration and polyhedra in rational arithmetic.
- **Pointer programs.** `tests/pointer_fuzz.py` is a second generator, built around helpers that allocate, copy, free and return pointers; each error of a run must have an alarm of that kind at that place. It found the unsound call rule that the first generator had missed.
- **Suite.** 66 hand-written programs with expected results, pinned in both directions.

Measured on one Intel Mac:

| Check | Result |
|---|---|
| Soundness fuzzing, seeds 5000000 to 5039999 | 40,000 programs, 320,000 runs, 16,421,649 block states compared, 121,702 runs ending in an error, all covered; 0 violations (measured before the octagon ghosts were included and the call rule was corrected) |
| The same with ghosts, seeds 1 to 3000 | 3,000 programs, 24,000 runs, 1,217,355 block states, 9,159 errors, all covered; 0 violations |
| Planted faults | 8 of 8 found, each within the first 250 programs |
| Comparison with clang and sanitizers | 200 programs, 600 runs: 356 equal results, 212 errors found by both, 30 errors no sanitizer looks for, 2 step limits, 0 differences |
| Integer, float and octagon unit checks | 23,779,078, no failure |
| Oracles | 300 octagon and 300 polyhedron cases, no mismatch |
| Suite | 32 safe programs, 30 without an alarm; all 34 seeded errors reported, 31 with a concrete witness, 10 definite |
| Pointer programs, seeds 1 to 300 | 1,800 runs, 1,059 ended in an error, all covered |
| Witnesses replayed under sanitizers | 22 of 22 fail as predicted |
| Certificates on the suite | 65 of 66 accepted; 83 of 84 tampered ones rejected (the survivor is still true) |
| Mutated sources, ASan and UBSan build | 2,800 in three seeds, no crash (one crash was found and fixed first) |
| Random programs with deliberate risk | 200 programs, 22,199 checks, 21,842 proved, 357 alarms, 107 reproduced concretely, 27 definite (all reproduced) |
| Time on generated programs | 5,145 lines 1.1 s; 20,444 lines 9.7 s; 50,908 lines 70 s (one thread) |

The 250 alarms on random programs that the search did not reproduce are an upper bound on false alarms, about 70 percent; 174 of them are lifetime alarms, which the generator mostly provokes by freeing linked lists. The generated programs for timing are written to be safe, so their proof rate says little.

## Limitations

- Not supported: `volatile`, `long double`, variable-length arrays, flexible array members, wide strings, `_Generic`, `_Atomic`, inline assembly, `setjmp`, definitions of variadic functions, nested designators, block-scope `extern`. These are rejected with a diagnostic.
- There is no analysis of threads or data races.
- The whole program must be in one file (with includes). Library functions without a model are approximated by "anything may change", and the report says so.
- Objects are assumed to be maximally aligned. Pointer arithmetic that leaves an object is only an error when the pointer is used, or when a subscript of a declared array is out of range.
- Evaluation order of calls within one expression is fixed left to right. Unsequenced side effects are found only on named scalars.
- `malloc` of more than 16,000,000 bytes is taken to fail, and by default any `malloc` may fail.
- Linked structures on the heap are imprecise: cells older than the latest one per site are merged, so freeing a list raises use-after-free and double-free alarms. Accumulating sums in loops usually raise overflow alarms.
- Arrays are not segmented in general; only the initialised prefix and the first NUL are tracked. String lengths come from the NUL bound, not from a full length domain.
- Octagons and polyhedra do not cross function calls.
- Memory still allocated at the end of `main` counts as a leak; unreachable blocks earlier do not.
- The certificate covers integer local variables only and rests on the listed assumptions. The checker is incomplete: it rejects some correct certificates (one in the suite).
- Analysis time grows faster than linearly: calls are re-analysed per call string and the whole memory is carried along.

## Licence

MIT
