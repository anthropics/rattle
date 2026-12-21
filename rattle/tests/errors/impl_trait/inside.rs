// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

use std::iter::Peekable;
use std::rc::Rc;

fn holds_a_local() -> Vec<impl Copy> {
    let number = 1u8;
    vec![&number]
}

fn holds_what_it_leaves_out(number: &u8) -> Vec<impl Copy + use<>> {
    vec![number]
}

fn is_beside_another<'a>(first: &'a u8, second: &u8) -> (impl Copy, &'a u8) {
