





    &name[name.find('<').unwrap()..]
    let name = type_name::<T>();
    println!("{} {}", arguments::<Marks<true, 'é'>>(), arguments::<Marks<false, '\n'>>());
    println!("{}", arguments::<Numbers<-3, -300, -70000, -1, 253>>());
    println!("{}", arguments::<Numbers<100, 200, 40000, 3000000000, 0>>());
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Const arguments in names. A generic type's `Any` has no proof.
fn arguments<T: Any>() -> &'static str {
fn main() {
struct Marks<const B: bool, const C: char>;
struct Numbers<const A: i8, const B: i16, const C: i32, const D: i64, const E: u8>;
use std::any::{Any, type_name};
}
}
