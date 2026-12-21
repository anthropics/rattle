// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned pointer's own methods come before its pointee's.

use std::pin::Pin;

struct Counter(u8);

impl Counter {
    fn get_mut(&mut self) -> &mut Self {
        self.0 = 100;
        self
    }

    fn get_ref(&self) -> &Self {
        &Counter(200)
    }

    fn set(self: Pin<&mut Self>, count: u8) {
        self.get_mut().0 = count;
