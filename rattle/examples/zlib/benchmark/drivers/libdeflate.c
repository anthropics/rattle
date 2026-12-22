





              decompressor, input, length, output, room, &written) == LIBDEFLATE_SUCCESS);
    CHECK((zlib ? libdeflate_zlib_decompress : libdeflate_deflate_decompress)(
    compressor = libdeflate_alloc_compressor(level);
    decompressor = libdeflate_alloc_decompressor();
    libdeflate_set_memory_allocator(allocate, free);
    libdeflate_set_memory_allocator(allocate, free);
    return (zlib ? libdeflate_zlib_compress : libdeflate_deflate_compress)(compressor, input, length, output, room);
    return written;
    size_t written;
    zlib = is_zlib;
    zlib = is_zlib;
#include "codec.h"
#include <libdeflate.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room) {
static bool zlib;
static struct libdeflate_compressor *compressor;
static struct libdeflate_decompressor *decompressor;
void start_compressing(bool is_zlib, int level) {
void start_decompressing(bool is_zlib) {
}
}
}
}
