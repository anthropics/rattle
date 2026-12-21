// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Calls back on several kinds of thread and stack.

#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>

typedef uint64_t (*Callback)(uint64_t);

static _Atomic uint64_t dropped;

uint64_t add_to_dropped(uint64_t amount) { return dropped += amount; }

// It has values of its own in the registers that a callee must keep.
uint64_t call_here(Callback callback, uint64_t argument) {
    register uint64_t a __asm__("rbx") = 1, b __asm__("r12") = 2, c __asm__("r13") = 3;
    register uint64_t d __asm__("r14") = 4, e __asm__("r15") = 5;

    __asm__ volatile("" : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e));
    uint64_t result = callback(argument);
    __asm__ volatile("" : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e));

    if (a != 1 || b != 2 || c != 3 || d != 4 || e != 5) abort();
    return result;
}

static void *call_twice(void *callback) {
    call_here(callback, 1);
    return (void *)call_here(callback, 2);
}

uint64_t call_twice_on_new_thread(Callback callback) {
    pthread_attr_t small;
    pthread_attr_init(&small);
    pthread_attr_setstacksize(&small, 32768);

