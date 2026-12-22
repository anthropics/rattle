






        assert!(*self.0 == 0);
    assert!(*boxed.0 == 1 && maybe.is_some() && listed[0].1 == "c");
    assert!(count == 2);
    count += 1;
    fn drop(&mut self) {
    let boxed = Box::new(Named(&count, String::from("a")));
    let listed = vec![Named(&count, String::from("c"))];
    let maybe = Some(Named(&count, String::from("b")));
    let mut count = 1;
    type Guard = Reads<'a>;
    type Guard;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A drop needs nothing of an associated type that no field has, so a borrow in it may have ended.
fn main() {
impl Drop for Reads<'_> {
impl<'a> Tagged for &'a u8 {
struct Named<T: Tagged>(T, String);
struct Reads<'a>(&'a u8);
trait Tagged {
}
}
}
}
