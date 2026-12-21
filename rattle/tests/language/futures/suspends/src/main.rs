// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::future::{Future, poll_fn};
use std::pin::pin;
use std::task::{Context, Poll, Waker};

struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        print!(" -{}", self.0);
    }
}

async fn later(mut waits: u32, value: u64) -> u64 {
    poll_fn(move |_: &mut Context<'_>| {
        if waits == 0 {
            return Poll::Ready(value);
        }
        waits -= 1;
        Poll::Pending
    })
    .await
}

fn add(total: &mut u64, value: u64) {
    *total += value;
}

/// `flagged` has a drop flag, `total` lives in the frame, and `first` and `second` can share a slot.
async fn work(moved: Loud, gives_up: bool, waits: [u32; 3]) -> u64 {
    let flagged = Loud("flagged");
    let mut total = 1;
    let first = later(waits[0], 10).await;
    add(&mut total, first);
    drop(moved);
    if gives_up {
        drop(flagged);
    }
    let second = later(waits[1], 200).await;
