// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// What main.c and the file of a library give each other.
#include <stdio.h>
#include <stdlib.h>

typedef unsigned char byte;

#define CHECK(condition) \
    if (!(condition)) fprintf(stderr, "failed: %s\n", #condition), exit(1)
