// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `set` drops a pinned value where it lies, and puts another there.

use std::future::Future;
use std::marker::PhantomPinned;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

struct Loud(u8, PhantomPinned);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn loud(number: u8) -> Loud {
    println!("make {number}");
    Loud(number, PhantomPinned)
}

struct Holder<'a> {
    slot: Pin<&'a mut Loud>,
}

