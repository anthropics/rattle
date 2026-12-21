// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

struct Wide {
    uint64_t a;
    double b;
    uint64_t c;
};

struct Wide reversed(struct Wide it) { return (struct Wide){it.c, it.b, it.a}; }

uint64_t address_of(const void *it) { return (uint64_t)it; }

static pthread_t adder;
static atomic_bool is_done;
static atomic_ulong added;
