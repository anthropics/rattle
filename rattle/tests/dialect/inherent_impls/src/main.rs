


















                $name
            fn name(&self) -> &'static str {
            }
        "alike"
        "alike"
        "optional"
        "other"
        "other"
        "widening"
        $(impl Holder<$held> {
        })*
    "flag": bool,
    "float": f32,
    "integer": u8,
    "marked": &dyn for<'unused> Marked,
    "narrow": fn(u8),
    "wide": fn(u16),
    ($($name:literal: $held:ty,)*) => {
    arguments();
    fn kind() -> &'static str {
    fn kind() -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    println!("{}, {}", Holder(1).name(), Holder(1.0).name());
    println!("{}, {}", Holder::<fn(u32)>(wider).name(), Holder::<&dyn Marked>(&1u8).name());
    println!("{}, {}", Holder::<fn(u8)>(narrow).name(), Holder::<fn(u16)>(wide).name());
    println!("{}, {}", Pair(1u32, 2).name(), Pair(1u8, 2u16).name());
    println!("{}, {}", Pair(true, Some(false)).name(), Pair(1u8, true).name());
    println!("{}, {}", Pair::<u8, u8>::kind(), Pair::<u8, bool>::kind());
    repeated_parameters();
    }
    }
    }
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A type has the members of just those inherent impls whose headers fit it.
/// Lookup finds these only where no inherent impl has them.
fn arguments() {
fn main() {
fn narrow(_: u8) {}
fn repeated_parameters() {
fn wide(_: u16) {}
fn wider(_: u32) {}
impl Marked for u8 {}
impl Pair<u8, u16> {
impl<A, B> Fallback for Pair<A, B> {}
impl<T> Fallback for Holder<T> {}
impl<T> Pair<T, Option<T>> {
impl<T> Pair<T, T> {
macro_rules! names {
names! {
struct Holder<T>(T);
struct Pair<A, B>(A, B);
trait Fallback {
trait Marked {}
}
}
}
}
}
}
}
}
}
