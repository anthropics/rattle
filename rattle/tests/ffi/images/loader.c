// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Loads a shared object, and lets go of it while a thread that called it is still alive.

#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>

static void *library;

static void *call_and_close(void *unused) {
    uint64_t (*sum_of_squares)(uint64_t) = dlsym(library, "sum_of_squares");
