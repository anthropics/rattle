











        false
        false
        Some(Ordering::Greater)
        Some(Ordering::Greater)
    &Level(1) < &Box::new(Level(2))
    fn eq(&self, _: &&Box<Level<T>>) -> bool {
    fn eq(&self, _: &Box<Self>) -> bool {
    fn partial_cmp(&self, _: &&Box<Level<T>>) -> Option<Ordering> {
    fn partial_cmp(&self, _: &Box<Self>) -> Option<Ordering> {
    for<'a> &'a Level<T>: PartialOrd,
    for<'a> &'a u8: PartialOrd<&'a T>,
    left < right
    left < right
    left < right
    T: std::ops::Deref<Target = u8>,
    }
    }
    }
    }
#[derive(PartialEq, PartialOrd)]
#[derive(PartialEq, PartialOrd)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The right operand isn't dereferenced where that could pass over another order.
/// The bound asks for a coercion, and the impl doesn't.
impl<T: ?Sized> PartialEq<Box<Self>> for Label<&T> {
impl<T: ?Sized> PartialOrd<Box<Self>> for Label<&T> {
impl<T> PartialEq<&Box<Level<T>>> for &Level<T> {
impl<T> PartialOrd<&Box<Level<T>>> for &Level<T> {
pub fn at_an_open_type() -> bool {
pub fn at_text<'a>(left: &Label<&'a str>, right: &Box<Label<&'a str>>) -> bool {
pub fn under_a_bound<T>(left: &u8, right: &mut T) -> bool
pub fn under_both<T: PartialOrd>(left: &Level<T>, right: &Box<Level<T>>) -> bool
pub struct Label<T>(T);
pub struct Level<T>(T);
use std::cmp::Ordering;
where
where
{
{
}
}
}
}
}
}
}
}
