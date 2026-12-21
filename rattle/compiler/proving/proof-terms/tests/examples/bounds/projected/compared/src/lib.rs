// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Written comparisons whose headers have an associated type.

use std::cmp::Ordering;

pub trait Sensor {
    type Unit;
}

pub struct Reading<S> {
    pub sensor: S,
    pub amount: u32,
}

