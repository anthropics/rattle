



            .number(*most)
            .quoted(digits)
            .term(at)
            .words("; compute a larger number from smaller ones, or use the native numbers, `Prim.Native.Nat`");
            .words("` is too large for `")
            .words("`, where a numeral is written out as that many constructors: the most is ")
        /// the type that it is checked against
        at: ShownTerm,
        digits: Quoted,
        let Finding::WrittenOutInConstructors { digits, at, most } = self;
        most: u64,
        to.words("the numeral `")
    /// A numeral is checked against a data type shaped like the natural numbers, and is more than `most`.
    fn word(&self, to: &mut Wording) {
    WrittenOutInConstructors = "numeral-too-large" {
    }
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NumeralTooLarge`: a numeral above the bound is checked against a data type where it would be written out in constructors.
/// What is found.
impl Worded for Finding {
pub enum Finding in NumeralTooLarge {
shaped! {
use super::{Quoted, ShownTerm, Worded, Wording};
}
}
}
