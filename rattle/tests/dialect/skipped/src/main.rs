// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Any tool's `skip` is erased.

#![formatter::skip::macros(pair)]

macro_rules! pair {
    () => { #[formatter::skip] const PAIR: [u8; 2] = [1,   2]; };
}
pair!();

#[formatter::skip::attributes(derive)]
#[derive(Clone)]
struct Point {
