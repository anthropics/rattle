// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each function is of a kind that the two calling conventions pass differently.

#include <stdint.h>

typedef struct { float x, y; } Point;
typedef struct { double weight; int32_t count; } Mixed;
typedef struct { uint64_t low, high; } Pair;
typedef struct { uint8_t bytes[21]; } Large;

Point add_points(Point a, Point b) { return (Point){a.x + b.x, a.y + b.y}; }

Mixed scale(Mixed it, int32_t by) { return (Mixed){it.weight * by, it.count * by}; }

// One register is left, so the pair goes on the stack and `last` gets that register.
uint64_t after_five(int a, int b, int c, int d, int e, Pair pair, uint64_t last) {
  return a + b + c + d + e + 10 * pair.low + 100 * pair.high + 1000 * last;
}

Large reversed(Large it) {
  Large result;
