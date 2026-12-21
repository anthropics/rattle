






















        0
        println!("finish");
        self.methods.push("write");
        self.methods.push("write_i128");
        self.methods.push("write_i16");
        self.methods.push("write_i32");
        self.methods.push("write_i64");
        self.methods.push("write_i8");
        self.methods.push("write_isize");
        self.methods.push("write_u128");
        self.methods.push("write_u16");
        self.methods.push("write_u32");
        self.methods.push("write_u64");
        self.methods.push("write_u8");
        self.methods.push("write_usize");
        self.words.push(word);
    fn finish(&self) -> u64 {
    fn write(&mut self, _: &[u8]) {
    fn write_i128(&mut self, _: i128) {
    fn write_i16(&mut self, _: i16) {
    fn write_i32(&mut self, _: i32) {
    fn write_i64(&mut self, _: i64) {
    fn write_i8(&mut self, _: i8) {
    fn write_isize(&mut self, _: isize) {
    fn write_u128(&mut self, _: u128) {
    fn write_u16(&mut self, _: u16) {
    fn write_u32(&mut self, _: u32) {
    fn write_u64(&mut self, word: u64) {
    fn write_u8(&mut self, _: u8) {
    fn write_usize(&mut self, _: usize) {
    id.hash(&mut journal);
    journal
    let apple = journal_of(TypeId::of::<Apple>()).words;
    let mut journal = Journal::default();
    methods: Vec<&'static str>,
    println!("{:?}", journal_of(TypeId::of::<Apple>()).methods);
    println!("{:?}", journal_of(TypeId::of::<Pear>()).methods);
    println!("{:?}", journal_of(TypeId::of::<u8>()).methods);
    println!("{}", apple == journal_of(TypeId::of::<Apple>()).words);
    println!("{}", apple == journal_of(TypeId::of::<Fruit>()).words);
    println!("{}", apple == journal_of(TypeId::of::<Pear>()).words);
    words: Vec<u64>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `TypeId` gives its hasher a single `u64`, which depends only on the type.
/// Notes each method that is called, and keeps the words that it gets.
fn journal_of(id: TypeId) -> Journal {
fn main() {
impl Hasher for Journal {
struct Apple;
struct Journal {
struct Pear;
type Fruit = Apple;
use std::any::TypeId;
use std::hash::{Hash, Hasher};
}
}
}
}
