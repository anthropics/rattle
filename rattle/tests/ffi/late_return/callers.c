// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Suspends a call on a coroutine, and resumes it only as its thread ends.

#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>

typedef uint64_t (*Callback)(void);

static ucontext_t scheduler, coroutine;
static char stack[32768];
static Callback body;
static uint64_t result, dropped;
static sem_t finished;

uint64_t add_to_dropped(uint64_t amount) { return dropped += amount; }

void suspend(void) { swapcontext(&coroutine, &scheduler); }

static void run(void) { result = body(); }

static void resume(void *unused) {
    swapcontext(&scheduler, &coroutine);
    sem_post(&finished);
}
