








        Self: 'static;
    fn get(self: Arc<Self>) -> &'a u8;
    fn keep(self: Arc<Self>) -> Box<dyn Fn()>
    object
    object.get()
    object.keep()
    where
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn kept<'a>(object: Arc<dyn Keeps + 'a>) -> Box<dyn Fn()> {
fn main() {}
fn opened<'a>(object: Arc<dyn Lends<'a> + 'a>) -> &'static u8 {
fn upcast<'a>(object: Arc<dyn Both + 'a>) -> Arc<dyn Base + 'static> {
trait Base {}
trait Both: Base {}
trait Keeps {
trait Lends<'a> {
use std::sync::Arc;
}
}
}
}
}
