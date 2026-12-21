// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Raw pointers and casts of bytes, in constants.

use std::cell::UnsafeCell;
use std::ffi::CStr;
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};
use std::slice;

const WORD: u64 = unsafe { mem::transmute([1u32, 2]) };
const HALF: u16 = unsafe { mem::transmute_copy(&0x0003_0004u32) };
const ZEROS: [u16; 3] = unsafe { mem::zeroed() };
const FILLED: u32 = unsafe { MaybeUninit::new(5).assume_init() };
const CLEARED: u32 = unsafe { MaybeUninit::zeroed().assume_init() };
const KEPT: u8 = ManuallyDrop::into_inner(ManuallyDrop::new(6));

const NOWHERE: NonNull<u8> = NonNull::<u64>::dangling().cast();
const NULL: *mut u8 = ptr::null::<u16>().cast::<u8>().cast_mut();

const THIRD: u8 = unsafe { ptr::read("text".as_ptr().add(3).sub(1)) };
const MIDDLE: &[u8] = unsafe { slice::from_raw_parts("text".as_ptr().add(1), 2) };
