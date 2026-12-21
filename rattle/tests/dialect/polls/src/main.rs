// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Polling or awaiting any future leaves no goal, and a late poll panics.

use std::future::{Future, poll_fn, ready};
use std::task::{Context, Poll, Waker};

fn block_on<F: Future>(mut future: F) -> F::Output {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = future.poll(&mut context) {
            return output;
        }
    }
}

/// Is pending this many times.
struct Pauses(u32);

impl Future for Pauses {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.0 == 0 {
            return Poll::Ready(());
        }
        self.0 -= 1;
