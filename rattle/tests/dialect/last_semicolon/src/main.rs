// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a macro's call is an expression, one `;` after what it writes counts for nothing.

macro_rules! five {
    () => {
        5;
    };
}

macro_rules! set {
    ($place:ident, $value:expr) => {
