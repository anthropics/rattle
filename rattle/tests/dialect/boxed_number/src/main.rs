// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Any error can be boxed, so the only written conversion doesn't decide a literal's type.

use std::error::Error;
use std::fmt;

#[derive(Debug)]
struct Code<T>(T);

impl fmt::Display for Code<i32> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("boxed")
    }
}

impl Error for Code<i32> {}

