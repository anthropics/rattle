








    (1u8, Rc::new(1u8))
    (first, second)
    all.iter().peekable()
    let number = 1u8;
    send(pair().0);
    send(pair().1);
    vec![&number]
    vec![number]
// Copyright 2026 Anthropic PBC
// Each of these is a mistake.
// SPDX-License-Identifier: Apache-2.0
fn holds_a_local() -> Vec<impl Copy> {
fn holds_what_it_leaves_out(number: &u8) -> Vec<impl Copy + use<>> {
fn is_beside_another<'a>(first: &'a u8, second: &u8) -> (impl Copy, &'a u8) {
fn pair() -> (impl Sized, impl Sized) {
fn promises_too_much(all: &[u8]) -> Peekable<impl Iterator<Item = &'static u8>> {
fn send<T: Send>(_: T) {}
fn sends_the_second() {
use std::iter::Peekable;
use std::rc::Rc;
}
}
}
}
}
}
