// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an `async` block captures, and when it drops that.

use std::future::Future;
use std::task::{Context, Poll, Waker};

struct Pause(bool);

impl Future for Pause {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }

    fn finish(pin self) {}
}

fn poll_at_most<F: Future>(polls: u32, mut future: F) -> Option<F::Output> {
    let mut context = Context::from_waker(Waker::noop());
    for _ in 0..polls {
        if let Poll::Ready(output) = future.poll(&mut context) {
            return Some(output);
        }
    }
    None
}

fn block_on<F: Future>(future: F) -> F::Output {
    poll_at_most(9, future).unwrap()
}

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("{} ", self.0);
    }
