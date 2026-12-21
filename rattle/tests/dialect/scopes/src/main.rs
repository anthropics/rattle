// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where items, impls and macros may be, and which of them a name means.

#[macro_use(count)]
extern crate shelf as library;

mod bodies;
mod crates;
mod literals;
mod modules;
