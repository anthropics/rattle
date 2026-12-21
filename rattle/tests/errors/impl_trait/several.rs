







    (1u8, 2u8)
    (it, it)
    all.iter()
    drop(all);
    drop(first);
    first = second;
    let (mut first, second) = pair();
    let all = vec![1];
    let first = things(&all).next();
    number
    type Item = &'a u8;
    type Item;
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn inner_breaks_promise(number: &u8) -> impl Gives<Item = impl Copy + 'static> {
fn mixes() {
fn outlives_its_source() {
fn pair() -> (impl Copy, impl Copy) {
fn second_breaks_promise<T: Copy>(it: T) -> (impl Copy, impl Copy + 'static) {
fn things(all: &[u8]) -> impl Iterator {
impl<'a> Gives for &'a u8 {
trait Gives {
}
}
}
}
}
}
}
}
