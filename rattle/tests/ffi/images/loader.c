




    dlclose(library);
    if (!library || pthread_create(&thread, 0, call_and_close, 0)) return 1;
    library = dlopen(words[1], RTLD_NOW);
    pthread_t thread;
    return (void *)is_wrong;
    return pthread_join(thread, &is_wrong) || is_wrong ? 2 : 0;
    uint64_t (*sum_of_squares)(uint64_t) = dlsym(library, "sum_of_squares");
    uintptr_t is_wrong = !sum_of_squares || sum_of_squares(10) != 385;
    void *is_wrong;
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
// Copyright 2026 Anthropic PBC
// Loads a shared object, and lets go of it while a thread that called it is still alive.
// SPDX-License-Identifier: Apache-2.0
int main(int count, char **words) {
static void *call_and_close(void *unused) {
static void *library;
}
}
