// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derive sees the docs of each variant and field, however they are written.

mod plain {
    #[derive(Debug, Default)]
    pub enum Kind {
        #[doc = "a"]
        #[default]
        First,
    }
}

macro_rules! Docs {
    derive() (enum $name:ident { $($(#[doc = $text:literal])* $variant:ident,)* }) => {
        impl $name {
            const DOCS: &str = concat!($($($text,)* "|",)*);
        }
    };
    derive() (struct $name:ident { $($(#[doc = $text:literal])* $field:ident: $type:ty,)* }) => {
        impl $name {
            const DOCS: &str = concat!($($($text,)* "|",)*);
        }
    };
}

macro_rules! pass { ($($token:tt)*) => { $($token)* }; }

#[derive(Docs)]
enum Direct {
    /// gone
    #[cfg(windows)]
    A,
    /// b
    B,
    #[doc = " c"]
    #[cfg_attr(unix, doc = " d")]
    C,
}

pass! {
    #[derive(Debug, Docs)]
    struct Passed {
        /// gone
