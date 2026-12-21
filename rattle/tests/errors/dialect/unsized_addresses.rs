




    NonNull::from(value)
    ptr::from_mut(value)
    value
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `?Sized` value may be a stand-in, so nothing may take or print its address.
fn converted<P: ?Sized>(value: &mut P) -> NonNull<P> {
fn printed<'a, P: ?Sized>(value: &'a &P) -> &'a dyn Pointer {
fn taken<P: ?Sized>(value: &mut P) -> *mut P {
use std::fmt::Pointer;
use std::ptr::{self, NonNull};
}
}
}
