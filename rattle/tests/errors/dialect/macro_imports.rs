// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An import takes the latest `macro_rules!`, and not what an earlier import or a glob brought.

macro_rules! value {
    () => { 0u8 };
}
pub(crate) use value;

macro_rules! value {
    () => { true };
}
pub(crate) use value as latest;

mod numbers {
    macro_rules! other {
        () => { 0u8 };
    }
    pub(crate) use other;
}

mod flags {
    use super::numbers::*;

    macro_rules! other {
