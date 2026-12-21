








        byte
    byte
    drop(V::view(byte));
    fn view(byte: &'a u8) -> &'a u8 {
    fn view(byte: &'a u8) -> Self::Seen;
    look::<u8>
    type Seen = &'a u8;
    type Seen;
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pointer to a function whose bound has a parent for all lifetimes, with an associated type left open.
fn look<V: Viewer>(byte: &u8) -> &u8 {
impl Viewer for u8 {}
impl<'a> View<'a> for u8 {
pub fn looker() -> fn(&u8) -> &u8 {
pub trait View<'a> {
pub trait Viewer: for<'a> View<'a> {}
}
}
}
}
