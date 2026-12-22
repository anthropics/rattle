









        Poll::Ready(self.0)
        println!("{it}");
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u8> {
    if let Poll::Ready(it) = future.poll(&mut Context::from_waker(Waker::noop())) {
    let mut named: Pin<Box<dyn Named>> = Box::pin(Ready(3));
    let mut plain: Pin<Box<dyn Future<Output = u8>>> = named;
    let sent: Pin<Box<dyn Future<Output = u8> + Send>> = Box::pin(async { 4 });
    plain = sent;
    show(named.as_mut());
    show(plain.as_mut());
    show(plain.as_mut());
    type Output = u8;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pinned pointer to a `dyn` sheds traits and markers, and stays pinned.
fn main() {
fn show(future: Pin<&mut dyn Future<Output = u8>>) {
impl Future for Ready {
impl Named for Ready {}
struct Ready(u8);
trait Named: Future<Output = u8> {}
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
}
}
}
