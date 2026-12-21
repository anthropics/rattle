









        &Counter(200)
        self
        self.0 = 100;
        self.get_mut().0 = count;
    // Only a shared pin has a `get_ref` of its own.
    clear(Box::pin(Some(1)).as_mut());
    count(Box::pin(Counter(0)).as_mut());
    counter.as_mut().get_mut().0 += 1;
    counter.as_mut().set(1);
    fn get_mut(&mut self) -> &mut Self {
    fn get_ref(&self) -> &Self {
    fn set(self: Pin<&mut Self>, count: u8) {
    println!("{}", counter.as_ref().get_ref().0);
    println!("{}", counter.get_ref().0);
    println!("{}", slot.as_ref().is_some());
    slot.as_mut().take();
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pinned pointer's own methods come before its pointee's.
fn clear(mut slot: Pin<&mut Option<u8>>) {
fn count(mut counter: Pin<&mut Counter>) {
fn main() {
impl Counter {
struct Counter(u8);
use std::pin::Pin;
}
}
}
}
