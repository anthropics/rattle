



                to.words("a sort being declared may occur only as the target of a field, not to the left of an arrow inside one (strict positivity)");
                to.words("this name is a recursive field or a sort of the declaration being checked, which a field's type may not mention (strict positivity is by shape: the sort appears only as a field's target); if the constructor was meant to make the type a set, that is done by a hub and spokes: antt's docs/primer-cubes.md, \"Set truncation and set quotients\"");
            Finding::LeftOfAnArrow => {
            Finding::TypeOfAFieldMentionsTheDeclaration => {
            }
            }
        match self {
        }
    /// A field's type mentions a recursive field, or a sort, of the declaration that is being checked.
    /// A type being declared stands to the left of an arrow inside a field's type.
    fn word(&self, to: &mut Wording) {
    LeftOfAnArrow = "left-of-an-arrow",
    TypeOfAFieldMentionsTheDeclaration = "type-of-a-field-mentions-the-declaration",
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NotStrictlyPositive`: a type that is being declared stands in a field's type where the grammar of signatures has no place for it (docs/kernel/signatures.md). In that grammar
//! positivity holds by the form alone.
/// What is found.
impl Worded for Finding {
pub enum Finding in NotStrictlyPositive {
shaped! {
use super::{Worded, Wording};
}
}
}
