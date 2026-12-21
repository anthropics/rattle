// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop around an `await` keeps what a later turn, or any way out of the loop, still needs.

use std::future::Future;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

struct Pause(bool);

impl Future for Pause {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, _context: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }
}

fn run<F: Future>(future: F) -> F::Output {
    let mut pinned = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = pinned.as_mut().poll(&mut context) {
            return output;
        }
    }
}

async fn beside(mut number: Option<u8>) -> Option<u8> {
    match &mut number {
        Some(found) => *found = 1,
        None => {
            for _ in 0..2 {
                Pause(false).await;
            }
        }
