









                break 'outer;
                continue 'outer;
                Pause(false).await;
                Pause(false).await;
            for _ in 0..2 {
            for _ in 0..2 {
            if turns % 2 == 0 {
            if turns > 4 {
            Pause(false).await;
            return output;
            return Poll::Ready(());
            total += step;
            turns += 1;
            }
            }
            }
            }
        if let Poll::Ready(output) = pinned.as_mut().poll(&mut context) {
        if self.0 {
        if turn == 2 {
        loop {
        None => {
        Poll::Pending
        self.0 = true;
        Some(found) => *found = 1,
        }
        }
        }
        }
        }
        } else {
    'outer: loop {
    assert_eq!(run(after(8)), 9);
    assert_eq!(run(beside(None)), None);
    assert_eq!(run(beside(Some(7))), Some(1));
    assert_eq!(run(in_an_outer_turn(8)), 4);
    fn poll(mut self: Pin<&mut Self>, _context: &mut Context<'_>) -> Poll<()> {
    for turn in 0..3 {
    let (last, mut turns) = (start / 2, 0u8);
    let (step, mut total) = (start / 2, 0);
    let mut context = Context::from_waker(Waker::noop());
    let mut pinned = pin!(future);
    loop {
    match &mut number {
    number
    total
    turns + last
    type Output = ();
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A loop around an `await` keeps what a later turn, or any way out of the loop, still needs.
async fn after(start: u8) -> u8 {
async fn beside(mut number: Option<u8>) -> Option<u8> {
async fn in_an_outer_turn(start: u8) -> u8 {
fn main() {
fn run<F: Future>(future: F) -> F::Output {
impl Future for Pause {
struct Pause(bool);
use std::future::Future;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
