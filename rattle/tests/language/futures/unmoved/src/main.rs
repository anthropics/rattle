









            break boxed.0;
            has_paused = true;
            Poll::Pending
            Poll::Ready(())
            poll_up_to(times, join_again(moves, Box::new((Noisy(2), 0))));
            poll_up_to(times, leave_early(moves));
            return println!("ready");
        boxed = Box::new((Noisy(turn),));
        for moves in [false, true] {
        if future.as_mut().poll(&mut context).is_ready() {
        if has_paused {
        if turn == 5 {
        let _moved = boxed.0;
        let _moved = boxed.0;
        pause().await;
        poll_up_to(times, break_out());
        println!("drop {}", self.0);
        return;
        turn += 1;
        }
        }
        }
        }
        } else {
    .await
    fn drop(&mut self) {
    for _ in 0..times {
    for times in 1..4 {
    if is_early {
    if moves {
    let boxed = Box::new((Noisy(1),));
    let mut boxed = Box::new((Noisy(3),));
    let mut context = Context::from_waker(Waker::noop());
    let mut future = Box::pin(future);
    let mut has_paused = false;
    let mut turn = 3;
    loop {
    pause().await;
    pause().await;
    poll_fn(move |_| {
    println!("canceling");
    println!("joined");
    }
    }
    }
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A box that one path moves out of, and an `await` on a path that doesn't.
async fn break_out() -> Noisy {
async fn join_again(moves: bool, boxed: Box<(Noisy, u8)>) {
async fn leave_early(is_early: bool) {
async fn pause() {
fn main() {
fn poll_up_to<F: Future>(times: u32, future: F) {
impl Drop for Noisy {
struct Noisy(u32);
use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
}
