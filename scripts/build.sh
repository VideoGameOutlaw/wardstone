#!/bin/sh
# Builds without CMake: scripts/build.sh [output directory] [extra compiler flags...]; JOBS limits parallel compiles
set -e
cd "$(dirname "$0")/.."
OUT=${1:-build}
if [ $# -gt 0 ]; then shift; fi
CXX=${CXX:-c++}
mkdir -p "$OUT"
LDX=""
[ "$(uname)" = Darwin ] && LDX="-Wl,-adhoc_codesign"
FLAGS="-std=c++20 -O2 -ffp-contract=off -Wall -Wextra -pthread $*"
n=0
for f in src/*.cpp checker/checker.cpp; do
  o="$OUT/$(basename "$f" .cpp).o"
  if [ ! -f "$o" ] || [ -n "$(find src -name '*.hpp' -newer "$o")" ] || [ "$f" -nt "$o" ]; then
    rm -f "$o"
    $CXX $FLAGS -c "$f" -o "$o" &
    n=$((n + 1))
    if [ $((n % ${JOBS:-4})) -eq 0 ]; then wait; fi
  fi
done
wait
for f in src/*.cpp checker/checker.cpp; do
  o="$OUT/$(basename "$f" .cpp).o"
  [ -f "$o" ] || { echo "$f did not compile" >&2; exit 1; }
done
$CXX $FLAGS $LDX "$OUT"/*.o -o "$OUT/wardstone"
