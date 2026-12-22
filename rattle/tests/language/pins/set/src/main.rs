










            println!("{result}");
        future.set(twice(number));
        if let Poll::Ready(result) = future.as_mut().poll(&mut context) {
        println!("drop {}", self.0);
        }
    boxed.as_mut().set(loud(3));
    boxed.set(loud(2));
    clear(pin!(Some(loud(5))));
    fn drop(&mut self) {
    for number in 2..4 {
    holder.slot.set(loud(4));
    let mut boxed = Box::pin(loud(1));
    let mut context = Context::from_waker(Waker::noop());
    let mut future = pin!(twice(1));
    let mut holder = Holder { slot: boxed.as_mut() };
    Loud(number, PhantomPinned)
    number * 2
    println!("make {number}");
    slot.set(None);
    slot: Pin<&'a mut Loud>,
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `set` drops a pinned value where it lies, and puts another there.
async fn twice(number: u8) -> u8 {
fn clear<T>(mut slot: Pin<&mut Option<T>>) {
fn loud(number: u8) -> Loud {
fn main() {
impl Drop for Loud {
struct Holder<'a> {
struct Loud(u8, PhantomPinned);
use std::future::Future;
use std::marker::PhantomPinned;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
