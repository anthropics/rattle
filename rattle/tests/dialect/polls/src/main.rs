










            println!("ready");
            return output;
            return Poll::Ready(());
        if let Poll::Ready(_) = future.poll(&mut context) {
        if let Poll::Ready(output) = future.poll(&mut context) {
        if self.0 == 0 {
        Poll::Pending
        self.0 -= 1;
        }
        }
        }
    fn finish(pin self) {}
    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
    future.await
    let mut context = Context::from_waker(Waker::noop());
    let mut context = Context::from_waker(Waker::noop());
    let mut future = double(1);
    loop {
    loop {
    Pauses(2).await;
    println!("{}", block_on(pass(double(21))));
    println!("{}", block_on(pass(poll_fn(|_| Poll::Ready(0)))));
    println!("{}", block_on(pass(ready(7))));
    type Output = ();
    x * 2
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Polling or awaiting any future leaves no goal, and a late poll panics.
/// Is pending this many times.
async fn double(x: u32) -> u32 {
async fn pass<F: Future>(future: F) -> F::Output {
fn block_on<F: Future>(mut future: F) -> F::Output {
fn main() {
impl Future for Pauses {
struct Pauses(u32);
use std::future::{Future, poll_fn, ready};
use std::task::{Context, Poll, Waker};
}
}
}
}
}
