// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Const arguments in names. A generic type's `Any` has no proof.

use std::any::{Any, type_name};

struct Marks<const B: bool, const C: char>;

struct Numbers<const A: i8, const B: i16, const C: i32, const D: i64, const E: u8>;

