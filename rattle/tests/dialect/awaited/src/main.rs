









            return output;
        if let Poll::Ready(output) = pinned.as_mut().poll(&mut context) {
        ready(self.retries + 1)
        ready(self.retries)
        }
    assert!(run(any(Request { retries: 2 })) == 3 && run(any(ready(4))) == 4);
    assert!(run(async { (&request).await }) == 1);
    assert!(run(async { request.await }) == 2);
    fn into_future(self) -> Ready<u32> {
    fn into_future(self) -> Ready<u32> {
    let mut context = Context::from_waker(Waker::noop());
    let mut pinned = Box::pin(future);
    let request = Request { retries: 1 };
    loop {
    retries: u32,
    type IntoFuture = Ready<u32>;
    type IntoFuture = Ready<u32>;
    type Output = u32;
    type Output = u32;
    value.await
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `await` makes a future of what isn't one.
async fn any<F: IntoFuture>(value: F) -> F::Output {
fn main() {
fn run<F: Future>(future: F) -> F::Output {
impl IntoFuture for &Request {
impl IntoFuture for Request {
struct Request {
use std::future::{Future, IntoFuture, Ready, ready};
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
