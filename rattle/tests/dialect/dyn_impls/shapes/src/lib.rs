// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` whose methods another crate calls.

pub trait Shape {
    fn sides(&self) -> u32;
}

