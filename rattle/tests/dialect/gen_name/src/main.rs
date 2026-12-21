// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `gen` is a name here, and `r#gen` is the same one.

mod gen;

#[derive(Debug)]
struct Age {
    gen: u8,
    #[cfg(any())]
    other: Missing,
}

trait Source {
    fn gen(&self) -> u8;
}

impl Source for i32 {
    fn r#gen(&self) -> u8 {
        4
    }
}

macro_rules! gen {
    (#[cfg($condition:meta)] $gen:expr) => {
        stringify!($condition)
