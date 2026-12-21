// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Awaits a `dyn`'s methods, whose futures differ in size.

use std::future::Future;
use std::task::{Context, Poll, Waker};

trait Store {
    async fn get(&self, key: u32) -> u32;
    async fn put(&mut self, value: &u32);
    async fn close(self) -> u32;
}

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

struct Memory(u32);

impl Store for Memory {
    async fn get(&self, key: u32) -> u32 {
        let _noisy = Noisy(key);
        pause().await;
        self.0 + key
    }

    async fn put(&mut self, value: &u32) {
        pause().await;
        self.0 = *value;
    }

    async fn close(self) -> u32 {
