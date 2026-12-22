





    it
    it
    it
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn longer<'a>(it: Pin<Box<dyn Named + 'a>>) -> Pin<Box<dyn Future<Output = u8>>> {
fn main() {}
fn sent(it: Pin<Box<dyn Named>>) -> Pin<Box<dyn Future<Output = u8> + Send>> {
fn unpinned<'a>(it: Pin<&'a mut dyn Named>) -> &'a mut dyn Future<Output = u8> {
trait Named: Future<Output = u8> {}
use std::future::Future;
use std::pin::Pin;
}
}
}
