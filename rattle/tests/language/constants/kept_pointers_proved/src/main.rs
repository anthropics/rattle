// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that holds such pointers, and doesn't follow them, has a verdict.

struct Holder<T>(*const T);

struct Writer(*mut u8);

const PAIR: (u32, u32) = (2, 3);

fn main() {
