











    *first = *second;
    let _erased: &dyn Any = &&byte;
    let byte = 1u8;
    let first = value.downcast_mut::<u8>().unwrap();
    let second = value.downcast_mut::<u8>().unwrap();
    TypeId::of::<Box<dyn Holds<'a> + 'static>>()
    TypeId::of::<Box<dyn Iterator<Item = &'a u8> + 'static>>()
    TypeId::of::<Box<dyn Part + 'a>>()
    TypeId::of::<Option<&'a u8>>()
    value.downcast_ref()
    value.downcast_ref::<Cell<&'a u8>>().unwrap().set(byte);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A downcast can't lengthen or shorten a lifetime.
fn borrows_twice(value: &mut dyn Any) {
fn hides_a_short_borrow() {
fn names_a_dyn_that_borrows<'a>(_part: &(dyn Part + 'a)) -> TypeId {
fn names_a_short_argument<'a>(_byte: &'a u8) -> TypeId {
fn names_a_short_borrow<'a>(_byte: &'a u8) -> TypeId {
fn names_a_short_item<'a>(_byte: &'a u8) -> TypeId {
fn outlives_its_source(value: &dyn Any) -> Option<&'static u8> {
fn writes_a_short_borrow<'a>(value: &'a dyn Any, byte: &'a u8) {
trait Holds<'a> {}
trait Part {}
use std::any::{Any, TypeId};
use std::cell::Cell;
}
}
}
}
}
}
}
}
