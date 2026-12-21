// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each call of an `async` closure picks the lifetimes of its arguments afresh.

use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

fn finish<F: Future>(work: F) -> F::Output {
    let mut work = pin!(work);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(answer) = work.as_mut().poll(&mut context) {
            break answer;
        }
    }
}

fn main() {
    let mut coins = 1u32;
    let triple = async |purse: &mut u32| *purse *= 3;
    finish(triple(&mut coins));
    coins += 1;
