// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same as `cloned_families`, for the dialect's `PartialEq`.

pub trait Hold {
    type Of<X: Copy + PartialEq>: PartialEq;

    fn hold<X: Copy + PartialEq>(it: X) -> Self::Of<X>;
}

impl Hold for bool {
    type Of<X: Copy + PartialEq> = Option<X>;

    fn hold<X: Copy + PartialEq>(it: X) -> Option<X> {
        Some(it)
    }
