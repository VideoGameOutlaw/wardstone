#pragma once
#include "util.hpp"
namespace ws {
// Returns 0 when no violation was found, 1 otherwise. Runs in four threads, results printed in seed order.
int fuzzCampaign(u64 seed, size_t count, size_t runs);
}
