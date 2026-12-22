




















            return Err(0);
        async move |value: u8| value + $by
        first + last
        if x == 0 {
        inner(2).await + inner(3).await
        let inner = async |y: u8| x + y + base;
        Ok(double(x).await)
        Poll::Pending => None,
        Poll::Ready(output) => Some(output),
        println!("body");
        println!("drop {}", self.0);
        self.0
        }
    ($by:expr) => {
    (run(call(1)), run(call(2)))
    arguments();
    captures();
    drop(call(Loud(4), Loud(5), (0, Loud(6)), 0));
    fn drop(&mut self) {
    fn number(&self) -> u8 {
    let (name, step) = (String::from("four"), 5u8);
    let add = async move |x: u8| x + step;
    let base = 1u8;
    let call = async |_kept: Loud, _: Loud, (first, _): (u8, Loud), last: u8| {
    let call = async || drop(taken);
    let early = async |x: u8| -> Result<u8, u8> {
    let future = call();
    let future = call(3);
    let future = call(Loud(1), Loud(2), (10, Loud(3)), 20);
    let length = async |text: &str| text.len();
    let mut pinned = Box::pin(future);
    let mut total = 0u8;
    let outer = async |x: u8| {
    let owned = Loud(7);
    let part = Loud(9);
    let taken = Loud(8);
    match pinned.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
    once(async |x| total += x);
    outer(10).await
    println!("called");
    println!("called");
    println!("called");
    println!("never polled");
    println!("{:?} {:?}", run(add(1)), run(add(2)));
    println!("{:?} {:?}", run(early(0)), run(early(4)));
    println!("{:?} {:?}", run(nested()), run(adder!(2)(3)));
    println!("{:?}", once(async move |x| owned.number() + x));
    println!("{:?}", once(async move |x| part.0 + x));
    println!("{:?}", run(future));
    println!("{:?}", run(length("three")));
    println!("{:?}", twice(async |x| double(x).await + name.len() as u8));
    println!("{total}");
    results();
    run(future)
    run(future);
    x * 2
    }
    }
    }
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An `async` closure's future owns the arguments until it ends, and runs the body when it is polled.
async fn double(x: u8) -> u8 {
async fn nested() -> u8 {
fn arguments() {
fn captures() {
fn main() {
fn once<F: FnOnce(u8) -> R, R: Future>(call: F) -> Option<R::Output> {
fn results() {
fn run<F: Future>(future: F) -> Option<F::Output> {
fn twice<F: Fn(u8) -> R, R: Future<Output = u8>>(call: F) -> (Option<u8>, Option<u8>) {
impl Drop for Loud {
impl Loud {
macro_rules! adder {
struct Loud(u8);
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
}
}
}
}
