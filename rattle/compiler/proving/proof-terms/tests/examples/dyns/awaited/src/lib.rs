// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Methods that return futures, through a `dyn` and through a bound.

use std::future::Future;
use std::pin::Pin;

pub trait Store {
    async fn get(&self) -> &u8;
    async fn put(&mut self, value: &u8);
}

impl Store for u8 {
    async fn get(&self) -> &u8 {
        self
    }

    async fn put(&mut self, value: &u8) {
        *self = *value;
    }
}

pub struct Layer(Box<dyn Store>);

impl Store for Layer {
    async fn get(&self) -> &u8 {
        self.0.get().await
    }

    async fn put(&mut self, value: &u8) {
        self.0.put(value).await
    }
}

pub async fn through_layers() -> u8 {
    let mut store: Box<dyn Store> = Box::new(Layer(Box::new(1u8)));
