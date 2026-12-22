









        CHECK(write(1, output, written) == written);
        fprintf(stderr, "%ld %zu\n", time, written);
        long start = now();
        long time = now() - start;
        madvise(next, ROOM, MADV_HUGEPAGE);
        next = aligned_alloc(1 << 21, ROOM);
        size_t length = read_file(file[1], input);
        size_t written = code(input, length, output, ROOM);
    // A library may examine the processor in its first call, so that one is for no data.
    // Only a fresh process, which has one file, leaves the output's pages for the call to touch.
    // time-batch.js puts files to warm up on first, and repeats the whole process.
    bool is_compressing = !strstr(task, "decompress"), is_zlib = strstr(task, "zlib");
    byte *input = aligned_alloc(64, ROOM), *output = aligned_alloc(64, ROOM);
    byte *memory = next;
    byte empty[] = {0x78, 0x9c, 3, 0, 0, 0, 0, 1};
    char *task = arguments[1], **files = arguments + 3;
    CHECK(count >= 5);
    CHECK(length >= 0 && close(file) == 0);
    clock_gettime(CLOCK_MONOTONIC, &time);
    code(is_zlib ? empty : empty + 2, is_compressing ? 0 : is_zlib ? 8 : 2, input, ROOM);
    else start_decompressing(is_zlib);
    for (char **file = files; *file; file += 2) {
    if (!next) {
    if (count > 5) memset(output, 1, ROOM);
    if (is_compressing) start_compressing(is_zlib, level);
    int file = open(path, O_RDONLY);
    int level = atoi(arguments[2]);
    next += (size / 64 + 1) * 64;
    return length;
    return memset(memory, 0, size);
    return time.tv_sec * 1000000000 + time.tv_nsec;
    size_t (*code)(byte *, size_t, byte *, size_t) = is_compressing ? compress_buffer : decompress_buffer;
    ssize_t length = read(file, input, ROOM);
    static byte *next;
    struct timespec time;
    }
    }
#define ROOM (1 << 26)
#include "codec.h"
#include <fcntl.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The driver for a library in C. Its state and buffers are made once, outside the timing.
int main(int count, char **arguments) {
static long now(void) {
static size_t read_file(const char *path, byte *input) {
void *allocate(size_t size) {
}
}
}
}
