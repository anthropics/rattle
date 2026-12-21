// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Upcasts in a length, a discriminant and a const argument.

trait Base {
    fn base(&self) -> usize;
}

trait Other {
    fn other(&self) -> usize;
}

trait Both: Base + Other {}

struct A(u8);

impl Base for A {
    fn base(&self) -> usize {
        self.0 as usize
    }
}

impl Other for A {
    fn other(&self) -> usize {
        self.0 as usize + 100
    }
}

impl Both for A {}

const PAIR: [u8; {
    let _: &dyn Base = &A(1) as &dyn Both;
