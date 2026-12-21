// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// For zlib-ng and zlib-rs too, which have zlib's interface.
#include "codec.h"
#include <zlib.h>

static void *allocate_items(void *, unsigned items, unsigned size) {
    return allocate(items * size);
}

static void keep(void *, void *) {}

static z_stream stream = {.zalloc = allocate_items, .zfree = keep};

void start_compressing(bool is_zlib, int level) {
    CHECK(deflateInit2(&stream, level, Z_DEFLATED, is_zlib ? 15 : -15, 8, Z_DEFAULT_STRATEGY) == Z_OK);
}

void start_decompressing(bool is_zlib) {
    CHECK(inflateInit2(&stream, is_zlib ? 15 : -15) == Z_OK);
}
