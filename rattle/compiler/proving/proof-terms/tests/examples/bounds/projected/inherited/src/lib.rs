









            day: self.day,
            era: self.era,
        Date {
        self.day == other.day
        self.day.cmp(&other.day)
        Some(self.day.cmp(&other.day))
        }
    fn clone(&self) -> Self {
    fn cmp(&self, other: &Self) -> Ordering {
    fn eq(&self, other: &Self) -> bool {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    pub day: u32,
    pub era: C::Era,
    type Era: Copy;
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Written impls for a type whose bound they have only as a supertrait.
impl<C: Solar> Clone for Date<C> {
impl<C: Solar> Eq for Date<C> {}
impl<C: Solar> Ord for Date<C> {
impl<C: Solar> PartialEq for Date<C> {
impl<C: Solar> PartialOrd for Date<C> {
pub struct Date<C: Calendar> {
pub trait Calendar {
pub trait Solar: Calendar {}
use std::cmp::Ordering;
}
}
}
}
}
}
