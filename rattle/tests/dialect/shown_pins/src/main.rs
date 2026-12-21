// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned pointer shows, and a pinned box clones, what it points to.

use std::fmt::{Debug, Display};
use std::pin::Pin;

#[derive(Clone, Debug)]
struct Point {
    x: u8,
}

fn both<T: Debug + Display>(value: T) -> String {
