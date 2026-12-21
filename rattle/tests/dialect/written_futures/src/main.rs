// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `impl Future` has only `poll`, and an `await` drops the future where it is once it is ready.

use std::cell::Cell;
use std::future::Future;
use std::marker::PhantomPinned;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
    }
}

struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

struct Stays {
    left: Cell<u32>,
    address: Cell<usize>,
    _field: Loud,
    _pinned: PhantomPinned,
}

impl Future for Stays {
    type Output = Loud;

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Loud> {
        self.address.set(&self.left as *const Cell<u32> as usize);
        if self.left.get() == 0 {
            return Poll::Ready(Loud("output"));
        }
        self.left.set(self.left.get() - 1);
        Poll::Pending
    }
}

impl Drop for Stays {
    fn drop(&mut self) {
        let is_there = self.address.get() == &self.left as *const Cell<u32> as usize;
        println!("drop stays, in place: {is_there}");
    }
}

fn stays(left: u32) -> Stays {
    Stays { left: Cell::new(left), address: Cell::new(0), _field: Loud("field"), _pinned: PhantomPinned }
}

struct Logged<F> {
