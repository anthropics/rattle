// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Written impls for a type whose bound they have only as a supertrait.

use std::cmp::Ordering;

pub trait Calendar {
    type Era: Copy;
}

pub trait Solar: Calendar {}

pub struct Date<C: Calendar> {
    pub era: C::Era,
    pub day: u32,
}

impl<C: Solar> Clone for Date<C> {
    fn clone(&self) -> Self {
        Date {
            era: self.era,
            day: self.day,
