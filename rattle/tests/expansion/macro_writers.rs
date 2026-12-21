// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro that writes an item, however another macro names it.

#[macro_export]
macro_rules! exported {
    () => { fn inner() -> u8 { 1 } };
}

macro_rules! local {
    () => { fn inner() -> u8 { 2 } };
}

macro_rules! by_crate {
    () => { fn by_crate() -> u8 { $crate::exported! {} inner() } };
}
