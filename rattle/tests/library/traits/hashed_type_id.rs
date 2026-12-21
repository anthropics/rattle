// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `TypeId` gives its hasher a single `u64`, which depends only on the type.

use std::any::TypeId;
use std::hash::{Hash, Hasher};

/// Notes each method that is called, and keeps the words that it gets.
#[derive(Default)]
struct Journal {
    methods: Vec<&'static str>,
    words: Vec<u64>,
}

impl Hasher for Journal {
    fn write_u64(&mut self, word: u64) {
        self.methods.push("write_u64");
        self.words.push(word);
    }

    fn finish(&self) -> u64 {
        println!("finish");
        0
    }

    fn write(&mut self, _: &[u8]) {
        self.methods.push("write");
    }

    fn write_u8(&mut self, _: u8) {
        self.methods.push("write_u8");
    }

    fn write_u16(&mut self, _: u16) {
        self.methods.push("write_u16");
    }

    fn write_u32(&mut self, _: u32) {
        self.methods.push("write_u32");
    }

    fn write_u128(&mut self, _: u128) {
        self.methods.push("write_u128");
    }

    fn write_usize(&mut self, _: usize) {
        self.methods.push("write_usize");
    }
