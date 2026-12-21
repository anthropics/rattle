// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An alias may stand for a `dyn`.

use std::rc::Rc;

trait Gauge {
    fn read(&self) -> u8;
    fn reset(&mut self);
}

impl Gauge for u8 {
    fn read(&self) -> u8 {
        *self
    }

    fn reset(&mut self) {
        *self = 0;
    }
}

