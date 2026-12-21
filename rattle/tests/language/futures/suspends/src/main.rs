









                print!("{waits:?} {gives_up} {polls}:");
                println!();
                run(work(Loud("moved"), gives_up, waits), polls);
            for polls in 0..5 {
            Poll::Pending => print!(" pending"),
            Poll::Ready(value) => return print!(" {value}"),
            return Poll::Ready(value);
            }
        drop(flagged);
        for gives_up in [false, true] {
        if waits == 0 {
        match future.as_mut().poll(&mut context) {
        Poll::Pending
        print!(" -{}", self.0);
        waits -= 1;
        }
        }
        }
    *total += value;
    .await
    add(&mut total, first);
    add(&mut total, second);
    add(&mut total, third);
    drop(moved);
    fn drop(&mut self) {
    for _ in 0..polls {
    for waits in [[0, 0, 0], [2, 0, 0], [1, 0, 2], [0, 3, 0], [1, 1, 1]] {
    if gives_up {
    kept * 2 + other.await
    let [one, other] = boxed;
    let _last = Loud("last");
    let boxed: [std::pin::Pin<Box<dyn Future<Output = u64>>>; 2] = [Box::pin(later(2, 5)), Box::pin(later(1, 7))];
    let first = later(waits[0], 10).await;
    let flagged = Loud("flagged");
    let kept = one.await;
    let mut context = Context::from_waker(Waker::noop());
    let mut future = pin!(future);
    let mut total = 1;
    let second = later(waits[1], 200).await;
    let third = later(waits[2], 3000).await;
    poll_fn(move |_: &mut Context<'_>| {
    println!();
    run(twice(later(0, 1), later(2, 2)), 9);
    run(twice(one, other), 9);
    total + second
    }
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// `flagged` has a drop flag, `total` lives in the frame, and `first` and `second` can share a slot.
async fn later(mut waits: u32, value: u64) -> u64 {
async fn twice<F: Future<Output = u64>>(one: F, other: F) -> u64 {
async fn work(moved: Loud, gives_up: bool, waits: [u32; 3]) -> u64 {
fn add(total: &mut u64, value: u64) {
fn main() {
fn run(future: impl Future<Output = u64>, polls: u32) {
impl Drop for Loud {
struct Loud(&'static str);
use std::future::{Future, poll_fn};
use std::pin::pin;
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
}
