
















        coroutines[index].uc_link = &scheduler;
        coroutines[index].uc_stack = (stack_t){.ss_sp = stacks[index], .ss_size = sizeof stacks[index]};
        getcontext(&coroutines[index]);
        makecontext(&coroutines[index], (void (*)(void))run_coroutine, 1, index);
    __asm__ volatile("" : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e));
    __asm__ volatile("" : "+r"(a), "+r"(b), "+r"(c), "+r"(d), "+r"(e));
    body = callback;
    call_here(callback, 1);
    for (int index = 0; index < 2; index++) {
    for (int turn = 0; turn < 4; turn++) swapcontext(&scheduler, &coroutines[turn % 2]);
    if (a != 1 || b != 2 || c != 3 || d != 4 || e != 5) abort();
    if (pthread_create(&thread, &small, call_twice, callback) || pthread_join(thread, &result)) abort();
    if (pthread_key_create(&key, call_once) || pthread_setspecific(key, callback)) abort();
    pthread_attr_init(&small);
    pthread_attr_setstacksize(&small, 32768);
    pthread_attr_t small;
    pthread_key_t key;
    pthread_t thread;
    register uint64_t a __asm__("rbx") = 1, b __asm__("r12") = 2, c __asm__("r13") = 3;
    register uint64_t d __asm__("r14") = 4, e __asm__("r15") = 5;
    return (uint64_t)result;
    return (void *)call_here(callback, 2);
    return result;
    return total;
    total += result;
    total = 0;
    uint64_t result = call_here(body, index);
    uint64_t result = callback(argument);
    void *result;
    }
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>
// Calls back on several kinds of thread and stack.
// Copyright 2026 Anthropic PBC
// Each call suspends once, so the first to start is also the first to return.
// It has values of its own in the registers that a callee must keep.
// SPDX-License-Identifier: Apache-2.0
static _Atomic uint64_t dropped;
static Callback body;
static char stacks[2][32768];
static ucontext_t scheduler, coroutines[2];
static uint64_t total;
static void *call_twice(void *callback) {
static void call_once(void *callback) { call_here(callback, 1); }
static void run_coroutine(int index) {
typedef uint64_t (*Callback)(uint64_t);
uint64_t add_to_dropped(uint64_t amount) { return dropped += amount; }
uint64_t call_here(Callback callback, uint64_t argument) {
uint64_t call_on_two_coroutines(Callback callback) {
uint64_t call_twice_on_new_thread(Callback callback) {
void call_as_this_thread_ends(Callback callback) {
void suspend(uint64_t index) { swapcontext(&coroutines[index], &scheduler); }
}
}
}
}
}
}
