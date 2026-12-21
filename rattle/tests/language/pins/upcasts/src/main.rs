// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned pointer to a `dyn` sheds traits and markers, and stays pinned.

use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

trait Named: Future<Output = u8> {}

struct Ready(u8);

impl Future for Ready {
    type Output = u8;

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
        Poll::Ready(self.0)
    }
}
