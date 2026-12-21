
























            return output;
            return Poll::Ready(Loud("output"));
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
        if self.0 < 3 { Poll::Pending } else { Poll::Ready(self.0) }
        if self.left.get() == 0 {
        let is_there = self.address.get() == &self.left as *const Cell<u32> as usize;
        Poll::Pending
        Poll::Ready(self.0)
        println!("drop stays, in place: {is_there}");
        println!("drop {}", self.0);
        self.0 += 1;
        self.address.set(&self.left as *const Cell<u32> as usize);
        self.inner.as_mut().poll(context)
        self.left.set(self.left.get() - 1);
        }
        }
    _field: Loud,
    _name: Loud,
    _pinned: PhantomPinned,
    address: Cell<usize>,
    block_on(all());
    drop(output);
    drop(output);
    drop(output);
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u32> {
    fn poll(mut self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<F::Output> {
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Loud> {
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
    inner: Pin<Box<F>>,
    left: Cell<u32>,
    let boxed: Pin<Box<dyn Future<Output = Loud>>> = Box::pin(stays(1));
    let is_pending = canceled.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending();
    let mut canceled = Box::pin(async { stays(5).await });
    let mut context = Context::from_waker(Waker::noop());
    let mut counter = Counter(0);
    let mut future = pin!(future);
    let output = boxed.await;
    let output = Logged { inner: Box::pin(stays(1)), _name: Loud("logged") }.await;
    let output = stays(2).await;
    loop {
    println!("awaited boxed");
    println!("awaited logged");
    println!("awaited");
    println!("pending: {is_pending}");
    println!("{} {}", (&mut counter).await, counter.0);
    println!("{}", Plain(7).await);
    println!("{}", timers::Timer { left: 2, name: String::from("timer") }.await);
    Stays { left: Cell::new(left), address: Cell::new(0), _field: Loud("field"), _pinned: PhantomPinned }
    type Output = F::Output;
    type Output = Loud;
    type Output = u32;
    type Output = u8;
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An `impl Future` has only `poll`, and an `await` drops the future where it is once it is ready.
async fn all() {
fn block_on<F: Future>(future: F) -> F::Output {
fn main() {
fn stays(left: u32) -> Stays {
impl Drop for Loud {
impl Drop for Stays {
impl Future for &mut Counter {
impl Future for Plain {
impl Future for Stays {
impl<F: Future> Future for Logged<F> {
struct Counter(u32);
struct Logged<F> {
struct Loud(&'static str);
struct Plain(u8);
struct Stays {
use std::cell::Cell;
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
}
}
}
}
}
}
