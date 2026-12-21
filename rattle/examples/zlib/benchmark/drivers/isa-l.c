// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include "codec.h"
#include <igzip_lib.h>

static const int DEFAULT_SIZES[] = {0, ISAL_DEF_LVL1_DEFAULT, ISAL_DEF_LVL2_DEFAULT, ISAL_DEF_LVL3_DEFAULT};
static struct isal_zstream *compressor;
static struct inflate_state *decompressor;
static byte *level_buffer;
static int format, chosen_level;

void start_compressing(bool is_zlib, int level) {
    format = is_zlib ? IGZIP_ZLIB : IGZIP_DEFLATE;
    chosen_level = level;
    compressor = allocate(sizeof *compressor);
    level_buffer = allocate(DEFAULT_SIZES[level]);
}

void start_decompressing(bool is_zlib) {
    format = is_zlib ? ISAL_ZLIB : ISAL_DEFLATE;
    decompressor = allocate(sizeof *decompressor);
}

size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
