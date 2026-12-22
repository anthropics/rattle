








                stringify!($($rest)*).bytes().filter(|it| *it == b'#').count()
            #[doc = "c"]
            #[doc = "d"]
            #[doc = "e"]
            const DOCS: &str = concat!($($($text,)* "|",)*);
            const DOCS: &str = concat!($($($text,)* "|",)*);
            first: [u8; $block],
            fn docs() -> usize {
            only: T,
            second: u8,
            }
        #[derive(Count)]
        #[derive(Count)]
        impl $name {
        impl<const N: usize> $name<N> {
        impl<T: Into<Rows<$n>>> $name<T> {
        struct Blocks<const N: usize = $block> {
        struct Shifted<T = Rows<$shift>> {
        }
        }
        }
        }
        }
    #[cfg(windows)]
    #[cfg(windows)]
    #[doc = "a"]
    #[doc = "b"]
    #[doc = "gone"]
    #[doc = "gone"]
    ($shift:expr, $block:block) => {
    assert!(<Blocks>::docs() == 2);
    assert!(<Shifted>::docs() == 1);
    assert!(Either::<Rows<2>>::DOCS == "b|");
    assert!(Rows::<2>::DOCS == "a|");
    derive() (enum $name:ident<T: Into<Rows<$n:block>>> { $($(#[doc = $text:literal])* $variant:ident($type:ty),)* }) => {
    derive() (struct $name:ident $($rest:tt)*) => {
    derive() (struct $name:ident<const N: usize = $n:block> { $($(#[doc = $text:literal])* $field:ident: $type:ty,)* }) => {
    first: u8,
    Left(T),
    Right(T),
    second: u8,
    };
    };
    };
    };
#[derive(Docs)]
#[derive(Docs)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A derive sees the docs of a type that has braces among its generics.
enum Either<T: Into<Rows<{ 2 }>>> {
fn main() {
macro_rules! Count {
macro_rules! Docs {
macro_rules! with_fragments {
struct Rows<const N: usize = { 1 + 1 }> {
with_fragments!(1 << 2, { 1 + 2 });
}
}
}
}
}
}
