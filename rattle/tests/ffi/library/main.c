// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>

size_t name_length(size_t index);
uint64_t triangle(uint64_t count);
uint64_t root_on_a_thread(uint64_t value);
size_t argument_count(void);

static size_t early_length;

__attribute__((constructor)) static void before_main(void) { early_length = name_length(2); }

static void *count_mistakes(void *unused) {
    uintptr_t mistakes = 0;
