// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

use alloc::boxed::Box;
use core::fmt;

/// A dependent's features aren't this crate's.
pub const IS_LOUD: bool = cfg!(feature = "loud");

#[non_exhaustive]
pub enum Unit {
    Bar,
    Pascal,
}

pub enum Fault {
    #[non_exhaustive]
    Stuck,
    #[non_exhaustive]
    Leaking(u8),
}

