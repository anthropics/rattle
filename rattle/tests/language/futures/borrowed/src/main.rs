// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrow of a future is a future, and what it lends keeps its progress.

use std::future::Future;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

/// It is ready on its third visit, with the number of visits.
struct Kettle {
    visits: u8,
}

impl Future for Kettle {
    type Output = u8;

    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
        self.visits += 1;
        if self.visits < 3 { Poll::Pending } else { Poll::Ready(self.visits) }
    }
}

fn cold() -> Kettle {
    Kettle { visits: 0 }
}

fn finish<F: Future>(work: F) -> F::Output {
    let mut work = pin!(work);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(answer) = work.as_mut().poll(&mut context) {
            break answer;
        }
    }
}

/// One visit, after which the borrower is dropped.
fn glance<F: Future>(work: F) -> bool {
    let mut context = Context::from_waker(Waker::noop());
    pin!(work).poll(&mut context).is_ready()
}

async fn doubled<F: Future<Output = u8>>(inner: F) -> u8 {
    inner.await * 2
}

async fn through_pin<F: Future>(inner: Pin<&mut F>) -> F::Output {
    inner.await
}

async fn through_object(inner: Pin<&mut (dyn Future<Output = u8> + '_)>) -> u8 {
    inner.await + 100
}

trait Nudge {
