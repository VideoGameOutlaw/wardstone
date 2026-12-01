// Bounded concrete search for inputs that trigger an alarm, and backward analysis.
#pragma once
#include "analyzer.hpp"
#include "interp.hpp"

namespace ws {

struct SearchResult { size_t runs = 0, coveredBlocks = 0, witnessed = 0; };
// Tries up to `budget` executions; alarms that really happen get their witness filled in.
SearchResult searchWitnesses(Abs& A, size_t budget, u64 seed);
// Replays a witness and returns true when the same error appears at the same place.
bool replay(const Program& P, const Alarm& a);
// Fills in a.precond with conditions on the function's inputs that every failing run satisfies.
void necessaryConditions(Abs& A, Alarm& a);
// Fills in the branch decisions on a shortest path to the alarm.
void explainPath(const Abs& A, Alarm& a);

}  // namespace ws
