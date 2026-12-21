








    CHECK(deflate(&stream, Z_FINISH) == Z_STREAM_END);
    CHECK(deflateInit2(&stream, level, Z_DEFLATED, is_zlib ? 15 : -15, 8, Z_DEFAULT_STRATEGY) == Z_OK);
    CHECK(inflate(&stream, Z_FINISH) == Z_STREAM_END);
    CHECK(inflateInit2(&stream, is_zlib ? 15 : -15) == Z_OK);
    deflateReset(&stream);
    inflateReset(&stream);
    point(input, length, output, room);
    point(input, length, output, room);
    return allocate(items * size);
    return stream.total_out;
    return stream.total_out;
    stream.avail_in = length;
    stream.avail_out = room;
    stream.next_in = input;
    stream.next_out = output;
#include "codec.h"
#include <zlib.h>
// Copyright 2026 Anthropic PBC
// For zlib-ng and zlib-rs too, which have zlib's interface.
// SPDX-License-Identifier: Apache-2.0
size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room) {
static void *allocate_items(void *, unsigned items, unsigned size) {
static void keep(void *, void *) {}
static void point(byte *input, size_t length, byte *output, size_t room) {
static z_stream stream = {.zalloc = allocate_items, .zfree = keep};
void start_compressing(bool is_zlib, int level) {
void start_decompressing(bool is_zlib) {
}
}
}
}
}
}
