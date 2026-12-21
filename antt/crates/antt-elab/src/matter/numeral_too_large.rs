// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NumeralTooLarge`: a numeral above the bound is checked against a data type where it would be written out in constructors.

use super::{Quoted, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NumeralTooLarge {
    /// A numeral is checked against a data type shaped like the natural numbers, and is more than `most`.
    WrittenOutInConstructors = "numeral-too-large" {
        digits: Quoted,
        /// the type that it is checked against
        at: ShownTerm,
        most: u64,
