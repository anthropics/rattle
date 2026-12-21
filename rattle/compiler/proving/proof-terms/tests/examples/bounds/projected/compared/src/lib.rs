






        self.amount == limit.amount
        Some(self.amount.cmp(&limit.amount))
    fn eq(&self, limit: &Limit<S::Unit>) -> bool {
    fn partial_cmp(&self, limit: &Limit<S::Unit>) -> Option<Ordering> {
    pub amount: u32,
    pub amount: u32,
    pub sensor: S,
    pub unit: U,
    type Unit;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Written comparisons whose headers have an associated type.
impl<S: Sensor> PartialEq<Limit<S::Unit>> for Reading<S> {
impl<S: Sensor> PartialOrd<Limit<S::Unit>> for Reading<S> {
pub struct Limit<U> {
pub struct Reading<S> {
pub trait Sensor {
use std::cmp::Ordering;
}
}
}
}
}
