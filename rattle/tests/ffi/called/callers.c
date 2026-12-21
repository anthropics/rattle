// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Calls back with each kind of value that the two calling conventions pass differently.

#include <stdbool.h>
#include <stdint.h>

typedef struct { float x, y; } Point;
typedef struct { double weight; int32_t count; } Mixed;
typedef struct { uint64_t low, high; } Pair;
typedef struct { uint8_t bytes[21]; } Large;

Point add_points(Point a, Point b);
Mixed scale(Mixed it, int32_t by);
uint64_t after_five(int a, int b, int c, int d, int e, Pair pair, uint64_t last);
Large reversed(Large it);
double ninth(double a, double b, double c, double d, double e, double f, double g, float h, double i, int times);
int64_t narrow_sum(int8_t a, uint8_t b, int16_t c, uint16_t d, bool e);
int8_t negated(int8_t it);

// C leaves the upper bits of a narrow argument's register undefined, so this fills them.
static int64_t with_dirty_registers(void) {
    int64_t (*wide)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t) = (void *)narrow_sum;
