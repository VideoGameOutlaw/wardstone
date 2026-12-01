// Concretisation check: does a concrete machine state lie inside an abstract one?
#pragma once
#include "analyzer.hpp"
#include "interp.hpp"

namespace ws {

struct SoundReport {
  size_t runs = 0, blocks = 0, errors = 0, covered = 0, definite = 0;
  std::vector<std::string> violations;
};
// Runs the program on the given inputs and compares every block entry with the invariants.
RunEnd checkRun(const Abs& A, const std::vector<i128>& inputs, const std::vector<int>& mallocFails, SoundReport& r, size_t maxSteps = 60000);
bool inside(const Abs& A, const State& s, const Interp& I, int fn, std::string& why);

}  // namespace ws
