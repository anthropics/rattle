// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NestedRecursion`: a type being declared stands inside another type in a field of its own constructor.

use super::{NamedItem, Quoted, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NestedRecursion {
    /// A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed by: `node : List T → T`.
    InsideAnotherType = "nested-recursion" {
        declared: Declared,
        written: Quoted,
        around: Around,
    },
}
}

shaped! {
/// The types that the declaration, or its `mutual` block, declares. (They are not admitted yet, and have no whole name so far: `whole()` is `None`.)
pub struct Declared(pub Vec<NamedItem>);
}

shaped! {
/// What stands around the type being declared, which decides what the advice says.
pub enum Around {
    /// a data type
    Data {
        named: NamedItem,
        constructors: Vec<NamedItem>,
    },
    /// a pair type, `A × B`
    Pair,
    /// a record type that has a name
    Record { named: NamedItem },
    /// a definition, which antt does not look through here
    Definition { named: NamedItem },
    /// a variable: there is no way round
    Variable,
    /// an extension type: no way round is known
    ExtensionType,
    /// a cubical subtype: no way round is known
    Subtype,
}
}

impl Worded for Declared {
    fn word(&self, to: &mut Wording) {
        let one = |to: &mut Wording, item: &NamedItem| {
            to.words("`").name(item).words("`");
        };
        match self.0.as_slice() {
            [only] => one(to, only),
            many => {
                to.words("a sort of this block (")
                    .list(many, ", ", one)
