





    CHECK(isal_deflate_stateless(compressor) == COMP_OK);
    CHECK(isal_inflate_stateless(decompressor) == ISAL_DECOMP_OK);
    chosen_level = level;
    compressor = allocate(sizeof *compressor);
    compressor->avail_in = length;
    compressor->avail_out = room;
    compressor->end_of_stream = 1;
    compressor->gzip_flag = format;
    compressor->level = chosen_level;
    compressor->level_buf = level_buffer;
    compressor->level_buf_size = DEFAULT_SIZES[chosen_level];
    compressor->next_in = input;
    compressor->next_out = output;
    decompressor = allocate(sizeof *decompressor);
    decompressor->avail_in = length;
    decompressor->avail_out = room;
    decompressor->crc_flag = format;
    decompressor->next_in = input;
    decompressor->next_out = output;
    format = is_zlib ? IGZIP_ZLIB : IGZIP_DEFLATE;
    format = is_zlib ? ISAL_ZLIB : ISAL_DEFLATE;
    isal_deflate_stateless_init(compressor);
    isal_inflate_init(decompressor);
    level_buffer = allocate(DEFAULT_SIZES[level]);
    return compressor->total_out;
    return decompressor->total_out;
#include "codec.h"
#include <igzip_lib.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
size_t compress_buffer(byte *input, size_t length, byte *output, size_t room) {
size_t decompress_buffer(byte *input, size_t length, byte *output, size_t room) {
static byte *level_buffer;
static const int DEFAULT_SIZES[] = {0, ISAL_DEF_LVL1_DEFAULT, ISAL_DEF_LVL2_DEFAULT, ISAL_DEF_LVL3_DEFAULT};
static int format, chosen_level;
static struct inflate_state *decompressor;
static struct isal_zstream *compressor;
void start_compressing(bool is_zlib, int level) {
void start_decompressing(bool is_zlib) {
}
}
}
}
