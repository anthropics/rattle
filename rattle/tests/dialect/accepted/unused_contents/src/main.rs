
















        &mut self.0[at]
        &self.0
        &self.0
        &self.0[at]
        &self.1
    assert!(bytes.len() == 2 && size_of_val(&bytes[1]) == 1);
    assert!(levels[0] == 400);
    assert!(size_of_val(&boxed[true]) == 4);
    assert!(wide[0] == 5);
    fn deref(&self) -> &[u8] {
    fn deref(&self) -> &str {
    fn index(&self, _: bool) -> &T {
    fn index(&self, at: usize) -> &T {
    fn index_mut(&mut self, at: usize) -> &mut T {
    let boxed = Box::new(Titled(7, String::new()));
    let bytes = Samples(vec![1, 2]);
    let mut levels = Samples(vec![200]);
    let wide = Samples(vec![5i64]);
    levels[0] <<= 1;
    type Output = T;
    type Output = T;
    type Target = [u8];
    type Target = str;
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A type's own `Index` uses no `Deref` to a slice or text, so that decides no literal, and needn't hold.
fn main() {
impl Deref for Samples<u8> {
impl Deref for Titled<u8> {
impl<T> Index<bool> for Titled<T> {
impl<T> Index<usize> for Samples<T> {
impl<T> IndexMut<usize> for Samples<T> {
struct Samples<T>(Vec<T>);
struct Titled<T>(T, String);
use std::ops::{Deref, Index, IndexMut};
}
}
}
}
}
}
