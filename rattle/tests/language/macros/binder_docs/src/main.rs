





                stringify!($($rest)*).bytes().filter(|it| *it == b'#').count()
            fn docs() -> usize {
            }
        #[doc = "e"]
        #[doc = "f"]
        both: Option<for<#[doc = "gone"] 'a, #[doc = "gone"] 'b> fn(&'a u8, &'b u8)>,
        impl $name {
        last: u8,
        }
    #[doc = "a"]
    #[doc = "b"]
    #[doc = "c"] u8,
    #[doc = "d"]
    assert!(<Braced>::docs() == 1);
    assert!(<Either>::docs() == 3);
    assert!(Plain::docs() == 2);
    Box<dyn for<#[doc = "gone"] 'a> Fn(&'a u8) -> u8>,
    derive() ($kind:ident $name:ident $($rest:tt)*) => {
    last: u8,
    One(for<#[doc = "gone"] 'a> fn(&'a u8)),
    read: for<#[doc = "gone"] 'a> fn(&'a u8) -> Option<Box<u8>>,
    Two {
    },
    };
#[derive(Count)]
#[derive(Count)]
#[derive(Count)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A doc on a binder in a field's type is erased, and those of the fields after it stay for a derive.
enum Either<const N: usize = { 1 }> {
fn main() {
macro_rules! Count {
struct Braced<const N: usize = { 1 }>(
struct Plain {
}
}
}
}
