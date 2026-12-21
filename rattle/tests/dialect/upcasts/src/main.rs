// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Upcasts, boxed receivers, and a `dyn Fn` as a closure.

use std::sync::Arc;

trait Named {
    fn name(&self) -> u8;

    fn into_name(self: Box<Self>, extra: u8) -> u8 {
        self.name() + extra
    }
}

trait Growing {
    fn grow(&mut self);
}

trait Plant: Growing + Named {}

struct Fern(u8);

impl Named for Fern {
    fn name(&self) -> u8 {
        self.0
    }
}

impl Growing for Fern {
    fn grow(&mut self) {
        self.0 += 1;
    }
}

impl Plant for Fern {}

impl Drop for Fern {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

impl Fern {
    /// This comes before the `Arc`'s own.
    fn clone(self: &Arc<Self>) -> u8 {
        self.0
    }
}

fn upcasts() {
