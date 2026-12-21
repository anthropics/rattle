





            /// In centimeters.
            /// The water rises.
            const NOTES: &str = stringify!($($members)*);
            Flood,
            height: u16,
        #[derive(Notes)]
        #[derive(Notes)]
        enum $enum {
        impl $name {
        struct $struct {
        }
        }
        }
    ($struct:ident, $enum:ident) => {
    assert!(Gauge::NOTES.contains("centimeters"));
    assert!(Phase::NOTES.contains("rises"));
    derive() ($kind:ident $name:ident $($members:tt)*) => {
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A derive sees a type's doc comments, even if a variable that is called like a keyword names the type.
fn main() {
macro_rules! Notes {
macro_rules! tide_types {
tide_types!(Gauge, Phase);
}
}
}
