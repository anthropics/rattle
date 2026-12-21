// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derive sees the docs of a type that has braces among its generics.

macro_rules! Docs {
    derive() (struct $name:ident<const N: usize = $n:block> { $($(#[doc = $text:literal])* $field:ident: $type:ty,)* }) => {
        impl<const N: usize> $name<N> {
            const DOCS: &str = concat!($($($text,)* "|",)*);
        }
    };
    derive() (enum $name:ident<T: Into<Rows<$n:block>>> { $($(#[doc = $text:literal])* $variant:ident($type:ty),)* }) => {
        impl<T: Into<Rows<$n>>> $name<T> {
            const DOCS: &str = concat!($($($text,)* "|",)*);
        }
    };
}

#[derive(Docs)]
struct Rows<const N: usize = { 1 + 1 }> {
    #[doc = "gone"]
    #[cfg(windows)]
    first: u8,
    #[doc = "a"]
    second: u8,
}

#[derive(Docs)]
enum Either<T: Into<Rows<{ 2 }>>> {
    #[doc = "gone"]
    #[cfg(windows)]
    Left(T),
    #[doc = "b"]
    Right(T),
}

