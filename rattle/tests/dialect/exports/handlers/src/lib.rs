// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library whose users need more of it than they can name.

pub mod prelude {
    pub use std::cmp::*;
    pub use std::collections::*;
}

mod markers {
    pub struct Signed;
}

pub trait Handler<M> {
    fn code(&self) -> u8;
}

impl Handler<markers::Signed> for i32 {
    fn code(&self) -> u8 {
        1
    }
}

