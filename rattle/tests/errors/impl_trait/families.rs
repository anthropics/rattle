













        (self, Rc::new(it))
    *giver(&1).give(1u8).0
    Box::new(move || drop(given))
    fn give<T>(self, it: T) -> Self::Of<T> {
    fn give<T>(self, it: T) -> Self::Of<T>;
    from
    giver(&local).give(1u8)
    giver(from).give(1u8)
    later(&local).await
    let given = giver(from).give(1u8);
    let local = 1;
    let local = 1;
    send(giver(&1).give(1u8));
    type Of<T> = (&'a u8, Rc<T>);
    type Of<T>;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A returned type's generic associated types are as unknown as a parameter's.
async fn awaits_a_local() -> impl Sized {
async fn later(from: &u8) -> impl Sized {
fn captures_it(from: &u8) -> Box<dyn FnOnce()> {
fn giver(from: &u8) -> impl Give {
fn looks_inside() -> u8 {
fn returns_a_local() -> impl Sized {
fn send(_: impl Send) {}
fn sends_it() {
impl<'a> Give for &'a u8 {
trait Give {
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
