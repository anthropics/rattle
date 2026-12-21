





        panic!("read {}", self.0);
    _alone = ManuallyDrop::new(Reads(&byte));
    _in_a_field = Holder(ManuallyDrop::new(Reads(&byte)), String::from("freed"));
    _in_a_vector = vec![ManuallyDrop::new(Reads(&byte))];
    fn drop(&mut self) {
    let (_alone, _in_a_field, _in_a_vector);
    let byte = 1;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `ManuallyDrop` may outlive what its value borrows, even if that value's drop would read it.
fn main() {
impl Drop for Reads<'_> {
struct Holder<T>(ManuallyDrop<T>, String);
struct Reads<'a>(&'a u8);
use std::mem::ManuallyDrop;
}
}
