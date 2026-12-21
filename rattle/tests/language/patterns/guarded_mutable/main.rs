// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A guard may borrow a `ref mut` variable whole.

fn is_one(value: &&mut u8) -> bool {
    **value == 1
}

fn by_method(mut boxed: Option<Box<u8>>) -> Option<Box<u8>> {
    match boxed {
        Some(ref mut it) if *it.as_ref() == 1 => **it = 2,
        _ => {}
    }
    boxed
}

fn in_closure(value: &mut Option<u8>) {
    match value {
        Some(it) if (|| is_one(&it))() => *it = 2,
        Some(it) => *it = 3,
        None => {}
    }
}

fn for_each_alternative(pair: &mut (u8, u8)) {
    match pair {
        (it, other) | (other, it) if is_one(&it) && !is_one(&other) => *it = *other,
        _ => {}
