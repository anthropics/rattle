// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A downcast can't lengthen or shorten a lifetime.

use std::any::{Any, TypeId};
use std::cell::Cell;

fn hides_a_short_borrow() {
    let byte = 1u8;
    let _erased: &dyn Any = &&byte;
}

fn outlives_its_source(value: &dyn Any) -> Option<&'static u8> {
    value.downcast_ref()
}

fn writes_a_short_borrow<'a>(value: &'a dyn Any, byte: &'a u8) {
    value.downcast_ref::<Cell<&'a u8>>().unwrap().set(byte);
}

fn names_a_short_borrow<'a>(_byte: &'a u8) -> TypeId {
    TypeId::of::<Option<&'a u8>>()
