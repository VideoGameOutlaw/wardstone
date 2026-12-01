// Error classes shared by the analyser and the concrete interpreter.
#pragma once
#include "util.hpp"

namespace ws {

enum class AK : uint8_t {
  OutOfBounds, NullDeref, Dangling, InvalidPtr, Misaligned, ReadOnlyWrite, Uninit, DivZero, Overflow, Shift, FloatOverflow, FloatNan, FloatCast,
  DoubleFree, InvalidFree, PtrCompare, BadCall, Overlap, Assertion, Leak, Unsequenced, Taint, Unreachable, NoTermination, MissingReturn, Count
};
inline const char* akName(AK k) {
  static const char* n[] = {"out-of-bounds", "null-dereference", "dangling-pointer", "invalid-pointer", "misaligned-access", "read-only-write",
    "uninitialised-read", "division-by-zero", "signed-overflow", "invalid-shift", "float-overflow", "float-nan", "float-to-int-range", "double-free",
    "invalid-free", "pointer-comparison", "bad-call", "overlapping-copy", "assertion", "memory-leak", "unsequenced", "tainted-sink", "unreachable",
    "non-termination", "missing-return"};
  return n[(int)k];
}
inline const char* akText(AK k) {
  static const char* n[] = {"access outside the bounds of an object", "dereference of a null pointer", "use of an object whose lifetime has ended",
    "use of a pointer that may not point to an object", "access through a misaligned pointer", "write to a read-only object", "read of an uninitialised value",
    "division by zero", "signed integer overflow", "invalid shift", "floating-point overflow to infinity", "invalid floating-point operation (NaN)",
    "floating-point value does not fit in the integer type", "object is freed twice", "free of a pointer that malloc did not return",
    "ordering or subtracting pointers into different objects", "call through an invalid function pointer or with the wrong type", "memcpy between overlapping regions",
    "assertion may fail", "allocated memory may be lost", "unsequenced side effects on the same object", "tainted value reaches a sink", "code is never reached",
    "loop has no reachable exit", "value of a function that returned nothing is used"};
  return n[(int)k];
}
inline int akCwe(AK k) {
  static const int c[] = {119, 476, 416, 465, 704, 471, 457, 369, 190, 1335, 1339, 1339, 681, 415, 590, 469, 628, 475, 617, 401, 758, 20, 561, 835, 394};
  return c[(int)k];
}

}  // namespace ws
