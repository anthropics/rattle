

    if (pthread_create(&thread, NULL, callback, argument) || pthread_join(thread, &result)) return 1;
    pthread_t thread;
    return (uint64_t)result;
    void *result;
#include <pthread.h>
#include <stdint.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
uint64_t call_on_new_thread(void *(*callback)(void *), void *argument) {
}
