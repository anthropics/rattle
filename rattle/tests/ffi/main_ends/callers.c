// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <pthread.h>
#include <unistd.h>

static void *outlive(void *unused) {
    usleep(200000);
    return 0;
