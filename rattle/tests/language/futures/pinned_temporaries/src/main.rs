// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pin!` moves its value, and its temporaries live as long as those of a borrow do.

use std::future::Future;
use std::pin::{Pin, pin};
use std::task::{Context, Poll, Waker};

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

struct Pair {
    left: Loud,
    count: u8,
}

fn run<F: Future>(future: Pin<&mut F>) -> Option<F::Output> {
    match future.poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(output) => Some(output),
        Poll::Pending => None,
    }
}

async fn read(loud: &Loud) -> u8 {
    loud.0
}

async fn own(loud: Loud) -> u8 {
    loud.0
}

fn number_of(loud: &Loud) -> &u8 {
    &loud.0
}

fn number() -> Result<u8, ()> {
    Ok(9)
}

macro_rules! count_of {
    ($pair:expr) => {
        $pair.count
    };
}

macro_rules! number_in {
    ($loud:expr) => {
        number_of(&$loud)
    };
}

macro_rules! pin_again {
    ($value:expr) => {
