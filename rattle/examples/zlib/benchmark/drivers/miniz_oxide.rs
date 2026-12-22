










        allocate(layout.size())
    (*COMPRESSOR).reset();
    (*COMPRESSOR).set_format_and_level(format, level as u8);
    (*DECOMPRESSOR).init();
    assert!(status == TDEFLStatus::Done);
    assert!(status == TINFLStatus::Done);
    COMPRESSOR = Box::into_raw(Box::default());
    DECOMPRESSOR = Box::into_raw(Box::default());
    FLAGS |= if is_zlib { TINFL_FLAG_PARSE_ZLIB_HEADER } else { 0 };
    fn allocate(size: usize) -> *mut u8;
    let (input, output) = (from_raw_parts(input, length), from_raw_parts_mut(output, room));
    let (input, output) = (from_raw_parts(input, length), from_raw_parts_mut(output, room));
    let (status, _, written) = compress(&mut *COMPRESSOR, input, output, TDEFLFlush::Finish);
    let (status, _, written) = decompress(&mut *DECOMPRESSOR, input, output, 0, FLAGS);
    let format = if is_zlib { DataFormat::Zlib } else { DataFormat::Raw };
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    written
    written
    }
#[global_allocator]
#[no_mangle]
#[no_mangle]
#[no_mangle]
#[no_mangle]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The functions of codec.h, for a library that has no interface to C.
extern "C" {
static ALLOCATOR: Allocate = Allocate;
static mut COMPRESSOR: *mut CompressorOxide = null_mut();
static mut DECOMPRESSOR: *mut DecompressorOxide = null_mut();
static mut FLAGS: u32 = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
struct Allocate;
unsafe extern "C" fn compress_buffer(input: *const u8, length: usize, output: *mut u8, room: usize) -> usize {
unsafe extern "C" fn decompress_buffer(input: *const u8, length: usize, output: *mut u8, room: usize) -> usize {
unsafe extern "C" fn start_compressing(is_zlib: bool, level: i32) {
unsafe extern "C" fn start_decompressing(is_zlib: bool) {
unsafe impl GlobalAlloc for Allocate {
use miniz_oxide::DataFormat;
use miniz_oxide::deflate::core::{compress, CompressorOxide, TDEFLFlush, TDEFLStatus};
use miniz_oxide::inflate::core::inflate_flags::*;
use miniz_oxide::inflate::core::{decompress, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;
use std::alloc::{GlobalAlloc, Layout};
use std::ptr::null_mut;
use std::slice::{from_raw_parts, from_raw_parts_mut};
}
}
}
}
}
}
