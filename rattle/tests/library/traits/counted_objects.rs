// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::any::Any;
use std::fmt::Debug;
use std::future::Future;
use std::rc::Rc;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

trait Base {
    fn add(self: Arc<Self>, more: u32) -> u32;
}

trait Both: Base + Debug {}

// The second field moves the value away from the counts.
#[derive(Debug)]
struct Loud(u32, u128);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

impl Base for Loud {
    fn add(self: Arc<Self>, more: u32) -> u32 {
        self.0 + more + 100 * Arc::strong_count(&self) as u32
    }
}

impl Both for Loud {}

trait Length {
    fn length(self: Rc<Self>) -> usize;
}

impl Length for String {
    fn length(self: Rc<Self>) -> usize {
        self.len() + 100 * Rc::strong_count(&self)
    }
}

trait Picks<T> {
    type Other;

    fn pick(self: Rc<Self>, first: T, second: Self::Other) -> (T, Self::Other);
}

impl Picks<u8> for String {
    type Other = char;

    fn pick(self: Rc<Self>, first: u8, second: char) -> (u8, char) {
