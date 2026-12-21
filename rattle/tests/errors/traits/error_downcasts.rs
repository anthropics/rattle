// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An error downcasts only to a type with no type parameter, and only from a `dyn Error + 'static`.

use std::error::Error;
use std::fmt;

fn generic_target(error: &(dyn Error + 'static)) -> bool {
    error.is::<Box<fmt::Error>>()
}
