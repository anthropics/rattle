





        _ => Told::BY_NONE,
        Some(How::ByArguments(told)) => told,
    /// by a later explicit argument's type: inferred wherever the name is applied to it
    /// for a position that was not examined
    /// only by the result type: inferred where the application is checked against a type,
    /// reported where it is synthesized
    ByArguments(Told),
    ByResult,
    how[before..].iter().copied().map(told_by).collect()
    let before = how.len().saturating_sub(own);
    match how {
    pub const UNKNOWN: Option<How> = Some(How::ByArguments(Told::BY_NONE));
    }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How an implicit place of a declared telescope is determined (spec §4.11), as a row keeps it. `antt_refiner` finds it out.
/// [`told_by`] of the last `own` positions of a telescope. (A declaration in a `module _` block is examined with the blocks' parameters in front, and inside the block its name takes its own positions alone.)
/// How an implicit position of a declared telescope is determined (spec §4.11, §5.4).
/// The later positions that tell an implicit with this verdict; none unless it is by arguments.
impl How {
pub enum How {
pub use antt_text::copy::Told;
pub(crate) fn told_among_the_last(how: &[Option<How>], own: usize) -> Vec<Told> {
pub(crate) fn told_by(how: Option<How>) -> Told {
}
}
}
}
