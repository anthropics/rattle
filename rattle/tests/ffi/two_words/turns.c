// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two calls overlap, each on a stack of C's own.

#include <stdint.h>
#include <ucontext.h>

typedef struct {
    uint64_t first, second;
} Pair;

typedef Pair (*Callback)(uint64_t);

static ucontext_t scheduler, coroutines[2];
static char stacks[2][32768];
static Callback body;
static uint64_t total;

