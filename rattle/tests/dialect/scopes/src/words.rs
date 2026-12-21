// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that start a contract in a `.rt` file are names here.

#[derive(Clone, Debug, Default, PartialEq)]
struct Package {
    requires: u8,
    #[cfg(any())]
    ensures: Missing,
    ghost: bool,
}

trait Needy {
    fn requires(&self) -> u8;
}

impl Needy for i32 {
    fn requires(&self) -> u8 {
        4
    }
