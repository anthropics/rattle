









        let inner: Box<dyn Fn(&[u8]) -> usize> = Box::new(|bytes| bytes.len());
        move |text| inner(text.as_bytes())
    // A statement of the block makes a `dyn` of its own.
    // The first closure gives the second its parameter's type.
    add(&mut built, item);
    assert!(list.len() == 1);
    assert!(measured(|text| text.len()) == 2);
    assert!(measured_twice(|text| text.len()) == 3);
    assert!(outer("abc") == 3);
    assert!(twice(|| 2) == 4);
    built
    function() + function()
    let list = build(|| Vec::<u8>::new(), 1, |list, item| list.push(item));
    let mut built = start();
    let outer: Box<dyn Fn(&str) -> usize> = Box::new({
    measure("a") + measure("bc")
    measure("ab")
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Closures that get their signatures and their kinds from what is around them.
fn build<T>(start: impl FnOnce() -> T, item: u8, add: impl FnOnce(&mut T, u8)) -> T {
fn main() {
fn measured(measure: impl Measure) -> usize {
fn measured_twice(measure: impl FnOnce(&str) -> usize + Measure) -> usize {
fn twice<F: FnOnce() -> u8 + Fn() -> u8>(function: F) -> u8 {
impl<F: Fn(&str) -> usize> Measure for F {}
trait Measure: Fn(&str) -> usize {}
}
}
}
}
}
