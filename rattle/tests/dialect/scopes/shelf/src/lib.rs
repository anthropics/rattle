// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a dependent sees of globs, impls in bodies and macros.

mod numbers {
    pub fn one() -> u8 {
        1
    }

    pub fn hidden() -> u8 {
        0
    }

    pub trait Twice {
        fn twice(&self) -> u8;
    }

    impl Twice for u8 {
        fn twice(&self) -> u8 {
            *self * 2
        }
    }
}

mod unnamed {
    pub use crate::numbers::Twice as _;
}

pub mod prelude {
    pub use crate::unnamed::*;
}

pub use numbers::*;

pub fn hidden() -> u8 {
    2
}
