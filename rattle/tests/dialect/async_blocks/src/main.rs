













            return Poll::Ready(());
            return Some(output);
        async { total * 2 }.await
        cancels_after(polls);
        drop(first);
        if let Poll::Ready(output) = future.poll(&mut context) {
        if self.0 {
        let _local = Loud(3);
        let known = number?;
        Pause(false).await;
        Pause(false).await;
        Pause(false).await;
        Pause(false).await;
        Poll::Pending
        print!("{} ", self.0);
        second.0
        self.0 = true;
        Some(known + 1)
        total += step;
        }
        }
    borrows();
    fn drop(&mut self) {
    fn finish(pin self) {}
    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
    for _ in 0..polls {
    for polls in 0..4 {
    let (first, second) = (Loud(1), Loud(2));
    let (step, mut total) = (5u32, 1u32);
    let add = |number: u32| async move { number + 10 };
    let doubled = block_on(async {
    let mut context = Context::from_waker(Waker::noop());
    let next = block_on(async move {
    let output = poll_at_most(polls, async move {
    None
    poll_at_most(9, future).unwrap()
    println!("{total} {doubled}");
    println!("{}", block_on(add(1)) + block_on(add(2)));
    println!("{}", next.unwrap_or(0));
    println!("{}", output.is_some());
    returns_early(None);
    returns_early(Some(1));
    type Output = ();
    }
    }
    }
    }
    });
    });
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an `async` block captures, and when it drops that.
fn block_on<F: Future>(future: F) -> F::Output {
fn borrows() {
fn cancels_after(polls: u32) {
fn main() {
fn poll_at_most<F: Future>(polls: u32, mut future: F) -> Option<F::Output> {
fn returns_early(number: Option<u32>) {
impl Drop for Loud {
impl Future for Pause {
struct Loud(u32);
struct Pause(bool);
use std::future::Future;
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
}
}
