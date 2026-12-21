// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An executor of boxed futures. Each borrows its own variable across an `await`.

use std::future::{Future, Ready, ready};
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

type Task = Pin<Box<dyn Future<Output = u32>>>;

struct Noisy(u32);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

async fn pause() {
    let mut has_paused = false;
    std::future::poll_fn(move |_| {
        if has_paused {
            Poll::Ready(())
        } else {
            has_paused = true;
            Poll::Pending
        }
    })
    .await
}

async fn count(name: u32, steps: u32) -> u32 {
    let _noisy = Noisy(name);
    let mut total = 0;
    let sum = &mut total;
    let mut step = 0;
    while step < steps {
        step += 1;
        *sum += step;
        pause().await;
    }
    total
