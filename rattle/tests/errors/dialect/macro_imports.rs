










        () => { 0u8 };
        () => { true };
        () => { true };
    () => { 0u8 };
    () => { true };
    (self::value!(), latest!(), flags::other!())
    later::other!()
    latest!()
    macro_rules! other {
    macro_rules! other {
    macro_rules! other {
    pub(crate) use other;
    pub(crate) use other;
    pub(crate) use other;
    pub(crate) use super::numbers::*;
    use super::numbers::*;
    }
    }
    }
// An import takes the latest `macro_rules!`, and not what an earlier import or a glob brought.
// But it doesn't take one that comes after it.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn accepted() -> (u8, bool, bool) {
fn also_accepted() -> u8 {
fn refused() -> u8 {
macro_rules! value {
macro_rules! value {
mod flags {
mod later {
mod numbers {
pub(crate) use value as latest;
pub(crate) use value;
}
}
}
}
}
}
}
}
