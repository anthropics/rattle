// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An imported name gains a meaning in another namespace late, through a chain of globs.

mod near {
    pub struct Value {}
    pub struct Macro;
    pub use crate::between::*;
}

mod between {
    pub use crate::far::*;
}

mod far {
