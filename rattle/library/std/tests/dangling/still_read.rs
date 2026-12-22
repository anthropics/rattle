









        assert!(*(*self.0).0 == 1);
        assert!(*self.0 == 1);
    _outer = Peeks(ManuallyDrop::new(Reads(&byte)));
    _pair = Pair(ManuallyDrop::new(Reads(&1)), Reads(&byte));
    _taken = ManuallyDrop::into_inner(ManuallyDrop::new(Reads(&byte)));
    fn drop(&mut self) {
    fn drop(&mut self) {
    let _outer;
    let _pair;
    let _taken;
    let byte = 1;
    let byte = 1;
    let byte = 1;
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a `ManuallyDrop` borrows has to last while anything can still read it.
fn by_a_sibling() {
fn by_an_outer_drop() {
fn once_taken_out() {
impl Drop for Peeks<'_> {
impl Drop for Reads<'_> {
struct Pair<T>(ManuallyDrop<T>, T);
struct Peeks<'a>(ManuallyDrop<Reads<'a>>);
struct Reads<'a>(&'a u8);
use std::mem::ManuallyDrop;
}
}
}
}
}
