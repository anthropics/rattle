


    clearenv();
    setenv("ADDED", "2", 1);
#define _GNU_SOURCE
#include <stdbool.h>
#include <stdlib.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
__attribute__((constructor)) static void before_main(void) {
bool adds(void) { return true; }
}
