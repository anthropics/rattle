



    bodies::check();
    crates::check();
    literals::check();
    modules::check();
    order::check();
    words::check();
#[macro_use(count)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Where items, impls and macros may be, and which of them a name means.
extern crate shelf as library;
fn main() {
mod bodies;
mod crates;
mod literals;
mod modules;
mod order;
mod words;
}
