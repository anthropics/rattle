













    body = callback;
    coroutine.uc_link = &scheduler;
    coroutine.uc_stack = (stack_t){.ss_sp = stack, .ss_size = sizeof stack};
    getcontext(&coroutine);
    if (pthread_create(&thread, NULL, start, callback) || pthread_join(thread, NULL)) abort();
    if (pthread_key_create(&key, resume) || pthread_setspecific(key, &finished)) abort();
    makecontext(&coroutine, run, 0);
    pthread_key_t key;
    pthread_t thread;
    return NULL;
    return result;
    sem_post(&finished);
    start_here(callback);
    swapcontext(&scheduler, &coroutine);
    swapcontext(&scheduler, &coroutine);
    while (sem_wait(&finished)) {}
#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>
#include <ucontext.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Suspends a call on a coroutine, and resumes it only as its thread ends.
__attribute__((constructor)) static void before_main(void) { sem_init(&finished, 0, 0); }
static Callback body;
static char stack[32768];
static sem_t finished;
static ucontext_t scheduler, coroutine;
static uint64_t result, dropped;
static void *start(void *callback) {
static void resume(void *unused) {
static void run(void) { result = body(); }
typedef uint64_t (*Callback)(void);
uint64_t add_to_dropped(uint64_t amount) { return dropped += amount; }
uint64_t wait_for_result(void) {
void start_here(Callback callback) {
void start_on_new_thread(Callback callback) {
void suspend(void) { swapcontext(&coroutine, &scheduler); }
}
}
}
}
}
