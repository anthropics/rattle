



















            break answer;
        if glance(self) { "done" } else { "waiting" }
        if let Poll::Ready(answer) = work.as_mut().poll(&mut context) {
        if self.visits < 3 { Poll::Pending } else { Poll::Ready(self.visits) }
        println!("{}", nudged.as_mut().nudge());
        self.visits += 1;
        }
    *unique += 1;
    borrows();
    boxes();
    fn nudge(self) -> &'static str {
    fn nudge(self) -> &'static str;
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
    for _ in 0..3 {
    inner.await
    inner.await * 2
    inner.await + 100
    Kettle { visits: 0 }
    let boxed = Pin::new(Box::new(6u8));
    let length = slice.len();
    let mut boxed = Box::new(cold());
    let mut context = Context::from_waker(Waker::noop());
    let mut context = Context::from_waker(Waker::noop());
    let mut fixed = pin!(doubled(cold()));
    let mut kettle = cold();
    let mut level = 4u8;
    let mut nudged = pin!(doubled(cold()));
    let mut object: Pin<Box<dyn Future<Output = u8>>> = Box::pin(doubled(cold()));
    let mut row = [1u8, 2, 3];
    let mut slice = Pin::new(&mut row[1..]);
    let mut unique = Pin::new(&mut level);
    let mut work = pin!(work);
    let seen = *unique;
    let shared = Pin::new(&level);
    loop {
    pin!(work).poll(&mut context).is_ready()
    plain_values();
    println!("{seen} {} {} {length} {row:?}", *shared, *boxed);
    println!("{} {}", finish(doubled(&mut kettle)), kettle.visits);
    println!("{} {}", glance(&mut boxed), boxed.visits);
    println!("{} {}", glance(&mut kettle), kettle.visits);
    println!("{} {}", glance(doubled(&mut kettle)), kettle.visits);
    println!("{}", finish(async { object.await + 1 }));
    println!("{}", finish(doubled(boxed)));
    println!("{}", finish(through_object(fixed)));
    println!("{}", glance(&mut object));
    println!("{}", glance(through_object(fixed.as_mut())));
    println!("{}", glance(through_object(object.as_mut())));
    println!("{}", glance(through_pin(fixed.as_mut())));
    slice[0] = 9;
    type Output = u8;
    visits: u8,
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A borrow of a future is a future, and what it lends keeps its progress.
/// It is ready on its third visit, with the number of visits.
/// One visit, after which the borrower is dropped.
async fn doubled<F: Future<Output = u8>>(inner: F) -> u8 {
async fn through_object(inner: Pin<&mut (dyn Future<Output = u8> + '_)>) -> u8 {
async fn through_pin<F: Future>(inner: Pin<&mut F>) -> F::Output {
fn borrows() {
fn boxes() {
fn cold() -> Kettle {
fn finish<F: Future>(work: F) -> F::Output {
fn glance<F: Future>(work: F) -> bool {
fn main() {
fn plain_values() {
impl Future for Kettle {
impl<F: Future> Nudge for Pin<&mut F> {
struct Kettle {
trait Nudge {
use std::future::Future;
use std::pin::{Pin, pin};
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
}
}
