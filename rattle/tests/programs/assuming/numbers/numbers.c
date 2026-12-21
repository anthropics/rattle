



  *a = *b;
  *b = old;
  uint32_t old = *a;
#include <stddef.h>
#include <stdint.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
uint32_t last(const uint32_t *all, size_t count) { return all[count - 1]; }
uint32_t quotient(uint32_t x, uint32_t y) { return x / y; }
void exchange(uint32_t *a, uint32_t *b) {
}
