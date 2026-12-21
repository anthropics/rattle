// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an implicit place of a declared telescope is determined (spec §4.11), as a row keeps it. `antt_refiner` finds it out.

pub use antt_text::copy::Told;

/// How an implicit position of a declared telescope is determined (spec §4.11, §5.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// by a later explicit argument's type: inferred wherever the name is applied to it
    ByArguments(Told),
    /// only by the result type: inferred where the application is checked against a type,
    /// reported where it is synthesized
    ByResult,
}

impl How {
