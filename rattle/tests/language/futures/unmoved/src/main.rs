// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A box that one path moves out of, and an `await` on a path that doesn't.

use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};

struct Noisy(u32);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

async fn pause() {
    let mut has_paused = false;
    poll_fn(move |_| {
        if has_paused {
            Poll::Ready(())
        } else {
            has_paused = true;
            Poll::Pending
        }
    })
    .await
}

async fn leave_early(is_early: bool) {
    let boxed = Box::new((Noisy(1),));
    if is_early {
        let _moved = boxed.0;
        return;
    }
    pause().await;
}

async fn join_again(moves: bool, boxed: Box<(Noisy, u8)>) {
    if moves {
