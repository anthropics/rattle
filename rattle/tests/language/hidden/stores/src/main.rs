

















            has_paused = true;
            Poll::Pending
            Poll::Ready(())
            return;
        if has_paused {
        if task.as_mut().poll(&mut context).is_ready() {
        let (first, second) = (store.get(10), store.get(20));
        let _noisy = Noisy(key);
        let keys = [key + 1; 100];
        let value = store.get(store.get(1).await).await;
        pause().await;
        pause().await;
        println!("closed {}", store.close().await);
        println!("drop {}", self.0);
        println!("{} {}", second.await, first.await);
        self.0
        self.0 + key
        self.0 = *value;
        self.0.close().await
        self.0.get(keys[0]).await + keys[99]
        self.0.put(value).await
        store.put(&value).await;
        }
        }
        } else {
    .await
    async fn close(self) -> u32 {
    async fn close(self) -> u32 {
    async fn close(self) -> u32;
    async fn get(&self, key: u32) -> u32 {
    async fn get(&self, key: u32) -> u32 {
    async fn get(&self, key: u32) -> u32;
    async fn put(&mut self, value: &u32) {
    async fn put(&mut self, value: &u32) {
    async fn put(&mut self, value: &u32);
    fn drop(&mut self) {
    for _ in 0..polls {
    for mut store in stores {
    let (mut task, mut context) = (Box::pin(future), Context::from_waker(Waker::noop()));
    let mut has_paused = false;
    let nested = Shifted(Box::new(Shifted(Box::new(Memory(5)))));
    println!("canceling");
    run(use_all(vec![Box::new(Memory(2)), Box::new(nested)]), 100);
    run(use_all(vec![Box::new(Shifted(Box::new(Memory(7))))]), 1);
    std::future::poll_fn(move |_| {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Awaits a `dyn`'s methods, whose futures differ in size.
/// It cancels a future that takes longer.
/// Its future holds the next one's, to any depth.
async fn pause() {
async fn use_all(stores: Vec<Box<dyn Store>>) {
fn main() {
fn run<F: Future>(future: F, polls: u32) {
impl Drop for Noisy {
impl Store for Memory {
impl Store for Shifted {
struct Memory(u32);
struct Noisy(u32);
struct Shifted(Box<dyn Store>);
trait Store {
use std::future::Future;
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
}
}
