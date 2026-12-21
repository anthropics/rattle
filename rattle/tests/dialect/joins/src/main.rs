












        &self.0
        *self
    // The earlier type stays if the later branch can take it.
    assert!(**kept == 1);
    assert!(*chosen == 1 && *both[1] == 2);
    assert!([&boxed, &plain][0].0);
    assert!(chosen == both[0]);
    assert!(chosen.read() == 1 && both[0].read() == 2);
    assert!(size_of_val(&plain) == 4);
    fn deref(&self) -> &u8 {
    fn read(&self) -> u8 {
    fn read(&self) -> u8;
    let (boxed, plain) = (Box::new(1u8), 2u8);
    let (boxed, plain) = (Box::new(Tagged(1)), Tagged(2));
    let (boxed, plain) = (Box::new(Tagged(true)), Tagged(false));
    let _both = [&boxed, &plain];
    let both = [&boxed, &plain];
    let both = [Box::new(2u8), owned];
    let both = [unique, shared];
    let chosen = if is_first { &1u8 } else { lent };
    let chosen = if is_first { &boxed } else { &plain };
    let chosen = if is_first { unique } else { shared };
    let kept = if is_first { &boxed } else { &twice };
    let twice = Box::new(Box::new(3u8));
    objects(true, &3u8, Box::new(4u8));
    pointers(true, std::ptr::null_mut(), std::ptr::null());
    targets(true);
    type Target = u8;
    unused_deref();
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A later branch or element can give the type that the earlier ones are coerced to.
/// A `Deref` that no coercion uses decides no literal, and needn't hold.
fn main() {
fn objects(is_first: bool, lent: &dyn Gauge, owned: Box<dyn Gauge>) {
fn pointers(is_first: bool, unique: *mut u8, shared: *const u8) {
fn targets(is_first: bool) {
fn unused_deref() {
impl Gauge for u8 {
impl std::ops::Deref for Tagged<u8> {
struct Tagged<T>(T);
trait Gauge {
}
}
}
}
}
}
}
}
