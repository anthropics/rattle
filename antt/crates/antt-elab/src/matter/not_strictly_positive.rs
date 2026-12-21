// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NotStrictlyPositive`: a type that is being declared stands in a field's type where the grammar of signatures has no place for it (docs/kernel/signatures.md). In that grammar
//! positivity holds by the form alone.

use super::{Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NotStrictlyPositive {
    /// A type being declared stands to the left of an arrow inside a field's type.
    LeftOfAnArrow = "left-of-an-arrow",
    /// A field's type mentions a recursive field, or a sort, of the declaration that is being checked.
    TypeOfAFieldMentionsTheDeclaration = "type-of-a-field-mentions-the-declaration",
