





    error.is::<Box<fmt::Error>>()
    error.is::<fmt::Error>()
    error.is::<T>()
// An error downcasts only to a type with no type parameter, and only from a `dyn Error + 'static`.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn borrowed<'a>(error: &'a (dyn Error + 'a)) -> bool {
fn generic_target(error: &(dyn Error + 'static)) -> bool {
fn main() {}
fn parameter<T: Error + 'static>(error: &(dyn Error + 'static)) -> bool {
use std::error::Error;
use std::fmt;
}
}
}
