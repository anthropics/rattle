// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A doc on a binder in a field's type is erased, and those of the fields after it stay for a derive.

macro_rules! Count {
    derive() ($kind:ident $name:ident $($rest:tt)*) => {
        impl $name {
            fn docs() -> usize {
                stringify!($($rest)*).bytes().filter(|it| *it == b'#').count()
            }
        }
    };
}

#[derive(Count)]
struct Plain {
    #[doc = "a"]
    read: for<#[doc = "gone"] 'a> fn(&'a u8) -> Option<Box<u8>>,
    #[doc = "b"]
    last: u8,
}

