// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A boxed `dyn` moves into an `Rc` or an `Arc`, whatever its size and alignment.

use std::fmt::Debug;
use std::rc::Rc;
use std::sync::Arc;

#[derive(Debug)]
#[repr(align(64))]
struct Wide(u8);

impl Drop for Wide {
    fn drop(&mut self) {
        println!("dropped {} at {}", self.0, std::ptr::from_ref(&*self).addr() % 64);
    }
}

fn boxes() -> [Box<dyn Debug>; 4] {
    [
        Box::new(()),
