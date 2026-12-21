// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

typedef struct { uint8_t bytes[2200000000]; } Large;

// `after` lies above `it` on the stack.
uint64_t ends(int a, int b, int c, int d, int e, int f, Large it, uint64_t after) {
