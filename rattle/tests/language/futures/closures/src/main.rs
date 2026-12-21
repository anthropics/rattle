// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` closure's future owns the arguments until it ends, and runs the body when it is polled.

use std::future::Future;
use std::task::{Context, Poll, Waker};

struct Loud(u8);

impl Loud {
    fn number(&self) -> u8 {
        self.0
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn run<F: Future>(future: F) -> Option<F::Output> {
    let mut pinned = Box::pin(future);
    match pinned.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(output) => Some(output),
        Poll::Pending => None,
    }
}

fn twice<F: Fn(u8) -> R, R: Future<Output = u8>>(call: F) -> (Option<u8>, Option<u8>) {
    (run(call(1)), run(call(2)))
}

fn once<F: FnOnce(u8) -> R, R: Future>(call: F) -> Option<R::Output> {
    let future = call(3);
    println!("called");
    run(future)
}

async fn double(x: u8) -> u8 {
    x * 2
}

fn arguments() {
    let call = async |_kept: Loud, _: Loud, (first, _): (u8, Loud), last: u8| {
        println!("body");
        first + last
    };
    let future = call(Loud(1), Loud(2), (10, Loud(3)), 20);
    println!("called");
    println!("{:?}", run(future));

    drop(call(Loud(4), Loud(5), (0, Loud(6)), 0));
    println!("never polled");
}

