





            return Poll::Ready(self.name.len());
        if self.left == 0 {
        Poll::Pending
        println!("drop {}", self.name);
        self.left -= 1;
        }
    fn drop(&mut self) {
    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<usize> {
    pub left: u32,
    pub name: String,
    type Output = usize;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A future from another crate.
impl Drop for Timer {
impl Future for Timer {
pub struct Timer {
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};
}
}
}
