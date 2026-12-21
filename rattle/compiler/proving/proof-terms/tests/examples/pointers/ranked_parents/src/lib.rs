// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a function whose bound has a parent for all lifetimes, with an associated type left open.

pub trait View<'a> {
    type Seen;

    fn view(byte: &'a u8) -> Self::Seen;
}

impl<'a> View<'a> for u8 {
    type Seen = &'a u8;

    fn view(byte: &'a u8) -> &'a u8 {
        byte
