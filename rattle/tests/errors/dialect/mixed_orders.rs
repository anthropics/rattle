// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The right operand isn't dereferenced where that could pass over another order.

use std::cmp::Ordering;

#[derive(PartialEq, PartialOrd)]
pub struct Level<T>(T);

impl<T> PartialEq<&Box<Level<T>>> for &Level<T> {
    fn eq(&self, _: &&Box<Level<T>>) -> bool {
        false
    }
}

impl<T> PartialOrd<&Box<Level<T>>> for &Level<T> {
    fn partial_cmp(&self, _: &&Box<Level<T>>) -> Option<Ordering> {
        Some(Ordering::Greater)
    }
}

pub fn at_an_open_type() -> bool {
    &Level(1) < &Box::new(Level(2))
}

pub fn under_a_bound<T>(left: &u8, right: &mut T) -> bool
where
    T: std::ops::Deref<Target = u8>,
    for<'a> &'a u8: PartialOrd<&'a T>,
