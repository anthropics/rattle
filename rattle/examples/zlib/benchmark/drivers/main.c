// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The driver for a library in C. Its state and buffers are made once, outside the timing.
#include "codec.h"
#include <fcntl.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define ROOM (1 << 26)

void *allocate(size_t size) {
    static byte *next;
    if (!next) {
        next = aligned_alloc(1 << 21, ROOM);
        madvise(next, ROOM, MADV_HUGEPAGE);
    }
    byte *memory = next;
    next += (size / 64 + 1) * 64;
    return memset(memory, 0, size);
}

static long now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec * 1000000000 + time.tv_nsec;
}

static size_t read_file(const char *path, byte *input) {
    int file = open(path, O_RDONLY);
    ssize_t length = read(file, input, ROOM);
