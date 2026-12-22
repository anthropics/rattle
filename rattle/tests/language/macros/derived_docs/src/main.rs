










            #[cfg(windows)]
            /// g
            /// gone
            /// h
            /// This one is no variant's.
            A,
            B,
            const DOCS: &str = concat!($($($text,)* "|",)*);
            const DOCS: &str = concat!($($($text,)* "|",)*);
            five
            let five = 5;
            only: u8,
        #[cfg(windows)]
        #[default]
        #[derive(Docs)]
        #[doc = "a"]
        $(#[$attribute])*
        /// e
        /// gone
        Computed = {
        enum Written {
        First,
        first: u8,
        impl $name {
        impl $name {
        second: u8,
        struct $name {
        Tuple(/** f */ u8),
        }
        }
        }
        }
        },
    #[cfg(windows)]
    #[cfg_attr(unix, doc = " d")]
    #[derive(Debug, Default)]
    #[derive(Debug, Docs)]
    #[doc = " c"]
    #[repr(u8)]
    ($(#[$attribute:meta])* $name:ident) => {
    /// b
    /// gone
    A,
    assert!(Direct::DOCS == " b| c d|");
    assert!(format!("{:?} {:?}", Passed { second: 1 }, plain::Kind::default()) == "Passed { second: 1 } First");
    assert!(Passed::DOCS == " e|");
    assert!(Written::DOCS == " g|" && Named::DOCS == " h|");
    B,
    C,
    derive() (enum $name:ident { $($(#[doc = $text:literal])* $variant:ident,)* }) => {
    derive() (struct $name:ident { $($(#[doc = $text:literal])* $field:ident: $type:ty,)* }) => {
    enum Nested {
    pub enum Kind {
    struct Passed {
    }
    }
    }
    };
    };
    };
#[derive(Docs)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A derive sees the docs of each variant and field, however they are written.
declare!(#[derive(Docs)] Named);
enum Direct {
fn main() {
macro_rules! declare {
macro_rules! Docs {
macro_rules! pass { ($($token:tt)*) => { $($token)* }; }
mod plain {
pass! {
}
}
}
}
}
}
