// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The functions of codec.h, for a library that has no interface to C.
use miniz_oxide::deflate::core::{compress, CompressorOxide, TDEFLFlush, TDEFLStatus};
use miniz_oxide::inflate::core::inflate_flags::*;
use miniz_oxide::inflate::core::{decompress, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;
use miniz_oxide::DataFormat;
use std::alloc::{GlobalAlloc, Layout};
use std::ptr::null_mut;
use std::slice::{from_raw_parts, from_raw_parts_mut};

static mut COMPRESSOR: *mut CompressorOxide = null_mut();
static mut DECOMPRESSOR: *mut DecompressorOxide = null_mut();
static mut FLAGS: u32 = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;

extern "C" {
    fn allocate(size: usize) -> *mut u8;
}

struct Allocate;

unsafe impl GlobalAlloc for Allocate {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        allocate(layout.size())
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
