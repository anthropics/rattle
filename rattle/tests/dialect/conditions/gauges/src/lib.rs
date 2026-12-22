








        core::write!(f, "level {}", self.level)
        self.level
    #[must_use = "it is all that this does"]
    #[non_exhaustive]
    #[non_exhaustive]
    #[track_caller]
    (*boxed).to_string()
    Bar,
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    Leaking(u8),
    Pascal,
    pub fn to_string(&self) -> u16 {
    pub level: u16,
    Stuck,
    }
    }
#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
#[derive(Default)]
#[doc(hidden)]
#[non_exhaustive]
#[non_exhaustive]
#[repr(transparent)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A dependent's features aren't this crate's.
impl fmt::Display for Reading {
impl Reading {
pub const IS_LOUD: bool = cfg!(feature = "loud");
pub enum Fault {
pub enum Unit {
pub fn level_in(boxed: Box<Reading>) -> u16 {
pub struct Reading {
use alloc::boxed::Box;
use core::fmt;
}
}
}
}
}
}
