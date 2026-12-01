# Theory and design

## Concrete semantics

A C file is preprocessed, parsed and type-checked in one pass, then lowered to a control-flow graph whose expressions have no side effects. Assignments, `++`, calls, `?:`, `&&` and `||` become statements or branches; where C leaves the order of operands open, the left operand is evaluated first, and a syntactic check reports unsequenced side effects on named scalars.

The concrete interpreter runs this graph on byte-accurate memory. A pointer is an object number and an offset. Every byte has an initialisation shadow with one bit per bit, so bit-fields are exact. Any undefined behaviour the tool knows about ends the run with an error kind and a source position. The target is LP64, little-endian, with signed `char` and IEEE 754 arithmetic in round-to-nearest.

Soundness means two things for every run, up to its first error: each concrete state at a block entry lies in the concretisation of an abstract state recorded for that block; and if the run ends in an error, an alarm of the same kind exists at the same position.

## Integer values

A value is a reduced product of three sets of mathematical integers: an interval, a congruence `x = r (mod m)`, and known bits of the 64-bit two's-complement pattern. Reduction moves interval ends to the nearest member of the congruence, fixes the leading bits that both interval ends share, turns known low bits into a congruence, and turns known bits into bounds. Arithmetic is done on mathematical integers (128-bit bounds that saturate) and a separate step converts to the C type: exact when the value fits, a shift of the interval when the whole interval wraps the same number of times, and otherwise the range of the type with the surviving low bits.

## Floating point

Intervals of doubles with a NaN flag. Results are rounded outwards by one unit in the last place, except for sums and products of small integers, which are exact. `float` results are rounded outwards again in the narrower format.

## Octagons

Difference-bound matrices over `+x` and `-x` with strong closure and integer tightening. Adding one constraint uses an incremental closure that considers paths through the new edge and its mirror once each. Each function has one pack of at most 22 dimensions, chosen from variables that occur in comparisons and subscripts, plus ghost dimensions. Expressions enter through interval-linear forms: a term that is not linear contributes its interval. A form is only used when the C operations in it cannot wrap. Widening drops unstable constraints and is applied to an unclosed matrix; the loop body works on a closed copy.

## Polyhedra

Double description with exact integer rows. Generators come from constraints by Chernikova's algorithm with lines handled separately and combinatorial adjacency; constraints come from generators by the same procedure on the dual cone. Packs have at most four variables, taken from assignments with coefficients or several variables. On 128-bit overflow, more than 200 generators or more than 24 constraints the pack is given up (top).

## Memory

Each variable, string literal and function is one abstract object. An allocation site has two: the most recent allocation, which allows strong updates, and all older ones together. An object holds cells keyed by bit offset and width, a default for bits without a cell (uninitialised, zero, anything), a size, and flags for lifetime. Writes that overlap a cell of another shape replace the remainder by opaque bytes. Unions are therefore byte-level reinterpretations: reading a field other than the one last written gives any value of its type.

Arrays of at most 64 scalars keep one cell per element; larger ones are smashed modulo the element size. Two extra facts recover what smashing loses: a certain initialised prefix, and a bound on the position of the first NUL byte. The prefix of a local array or a fresh heap block is also a ghost dimension of the octagon, so `i == prefix` is a loop invariant of an initialising loop; the element count of a heap block is another ghost, so `malloc(n * sizeof *p)` followed by `i < n` proves accesses in bounds.

A pointer is a set of (object, offset) pairs plus flags for NULL and unknown. When a variable's lifetime ends, pointers to it are redirected to a dead object, so a later life of the same variable does not revive them. A failed allocation is tracked by a guard: learning that the returned pointer is NULL removes the object.

## Iteration

Blocks are ordered by Bourdoncle's weak topological order. A loop is first unrolled (two iterations by default, more while its condition is decided), then iterated with joins, then with widening to thresholds taken from the program's constants, then narrowed. A narrowing step is kept only if the result is verified to be a post-fixpoint. States are partitioned by the values of up to two flag variables that only ever receive constants. A map of symbolic equalities lets a test of `ok` use the comparison that defined it.

Calls are analysed once per call string, with a small cache of entry and exit states. After 4000 contexts, further calls share one summary per function. Recursive functions are solved by a fixpoint over an entry and an exit summary; their addressable locals become summary objects.

After stabilisation a second pass visits every recorded state once and evaluates the checks.

## Alarms

An alarm is *definite* only when the state carries the flag "every execution reaches this point" and every value in it fails. The flag is lost at any branch that may go both ways, after any earlier possible error, and after recursion. It is *witnessed* when the bounded search found inputs that make the interpreter fail in the same way at the same place. Everything else is *possible*.

The search bisects the box of the first six inputs, then mutates executions that covered new edges, using constants of the program and bounds from the backward analysis.

The backward analysis starts from the failing condition and propagates necessary conditions to the function entry, intersecting every state with the forward invariant. If nothing remains, the alarm is reported as spurious by `explain`. It covers integer locals of one non-recursive function.

## Certificates

`wardstone certificate` re-runs the analysis with intervals and octagons only and one state per block, and writes the integer register variables of every function and context as a transition system with invariants. `checker/checker.cpp` shares no code with the analyser. For each block it starts from the claimed invariant, executes the steps on linear forms over fresh symbols, and checks by its own interval arithmetic and difference-bound closure that each outgoing edge satisfies the target's invariant and that each operation claimed safe is safe. What it does not check, and counts in its output: ranges of values loaded from memory or returned by calls, ranges at function entry, and the assumption that execution continues after a reported alarm. Recursive functions are not included.

## Taint

Values from `__wardstone_taint`, `getchar`, `fgets`, `getenv` and the entry function's parameters carry a flag that arithmetic, memory and copies propagate. Sinks are `__wardstone_sink`, allocation sizes, copy lengths, format strings and `system`. Only explicit flows are tracked; a branch on a tainted value does not taint what it assigns.
