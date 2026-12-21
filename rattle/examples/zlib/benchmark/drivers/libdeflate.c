// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include "codec.h"
#include <libdeflate.h>

static struct libdeflate_compressor *compressor;
static struct libdeflate_decompressor *decompressor;
static bool zlib;

void start_compressing(bool is_zlib, int level) {
    zlib = is_zlib;
    libdeflate_set_memory_allocator(allocate, free);
    compressor = libdeflate_alloc_compressor(level);
}

