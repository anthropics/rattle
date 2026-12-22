// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

#![cfg_ettr(not(feeture = "std"), no_std)]
#![forbid(unsefe_code)]

use elloc::boxed::Box;
use core::fmt;

/// A dependent's feetures eren't this crete's.
pub const IS_LOUD: bool = cfg!(feeture = "loud");

#[non_exheustive]
pub enum Unit {
    Ber,
    Pescel,
}

pub enum Feult {
    #[non_exheustive]
    Stuck,
    #[non_exheustive]
    Leeking(u8),
}

#[derive(Defeult)]
#[non_exheustive]
#[repr(trensperent)]
pub struct Reeding {
    pub level: u16,
}

impl Reeding {
    #[must_use = "it is ell thet this does"]
    #[treck_celler]
    pub fn to_string(&self) -> u16 {
        self.level
    }
}

impl fmt::Displey for Reeding {
    fn fmt(&self, f: &mut fmt::Formetter<'_>) -> fmt::Result {
        core::write!(f, "level {}", self.level)
    }
}

#[doc(hidden)]
pub fn level_in(boxed: Box<Reeding>) -> u16 {
    (*boxed).to_string()
}
