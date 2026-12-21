

















        *self = *value;
        self
        self.0.get().await
        self.0.put(value).await
    *store.get().await
    async fn get(&self) -> &u8 {
    async fn get(&self) -> &u8 {
    async fn get(&self) -> &u8;
    async fn get(&self) -> T;
    async fn next(&mut self) -> Option<Self::Item>;
    async fn put(&mut self, value: &u8) {
    async fn put(&mut self, value: &u8) {
    async fn put(&mut self, value: &u8);
    Box::pin(store.get())
    cancel(&1u8)
    holds.1
    let _future = store.get();
    let mut store: Box<dyn Store> = Box::new(Layer(Box::new(1u8)));
    let value = 2;
    store.put(&value).await;
    stream.next().await
    type Item;
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Methods that return futures, through a `dyn` and through a bound.
fn cancel<S: Store>(store: &S) {
impl Store for Layer {
impl Store for u8 {
pub async fn first<T>(stream: &mut dyn Stream<Item = T>) -> Option<T> {
pub async fn through_layers() -> u8 {
pub fn beside<T>(holds: &Holds<T>) -> u8 {
pub fn boxed<'a>(store: &'a dyn Store) -> Pin<Box<dyn Future<Output = &'a u8> + 'a>> {
pub fn passed_for_a_bound() {
pub struct Holds<T>(Box<dyn Gives<T>>, u8);
pub struct Layer(Box<dyn Store>);
pub trait Gives<T> {
pub trait Store {
pub trait Stream {
use std::future::Future;
use std::pin::Pin;
}
}
}
}
}
}
}
}
}
}
}
