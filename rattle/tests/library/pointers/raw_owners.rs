// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An owner goes through a raw pointer and back, whatever its value's size and alignment.

use std::fmt::Debug;
use std::{rc, sync};

#[derive(Debug)]
#[repr(align(64))]
struct Wide(u8);

#[derive(Debug)]
struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped");
    }
}

macro_rules! round_trip {
    ($name:ident, $module:ident, $Counted:ident) => {
        fn $name<T: Debug>(value: T) {
            let owner = $module::$Counted::new(value);
