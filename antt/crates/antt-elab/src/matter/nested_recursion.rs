






                            to.words("`").name(c).words("`");
                        .list(constructors, ", ", |to, c| {
                        .words(")");
                        })
                    .list(many, ", ", one)
                    .name(named)
                    .name(named)
                    .quoted(written)
                    .quoted(written)
                    .words(")");
                    .words("` is a definition, which antt does not look through here: if it unfolds to a type of that form, write that type out");
                    .words("` is headed by a variable, and whether the occurrence is strictly positive depends on what that stands for");
                    .words("` only stores values of the type being declared, declare a copy of it in the same `mutual` block as this declaration (start one if there is none)");
                    .words("`")
                    .words("`. So for `node : A → List (Rose A) → Rose A`: `data Forest A` with `fnil : Forest A` and `fcons : Rose A → Forest A → Forest A`, then `node : A → Forest A → Rose A`");
                    .words("if `")
                    to.words(", with a constructor for each of its own (")
                constructors,
                if !constructors.is_empty() {
                named,
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear().words("give the constructor one field for each component: for `c : ℕ × T → T`, `c : ℕ → T → T`");
                to.words(", and write the copy for `")
                to.words(". There is no way round here: `")
                to.words("a sort of this block (")
                }
            .clause(declared)
            .quoted(written)
            .words(" stands inside another type, `")
            .words("`, and a field's type may mention it only at its end, as `X …` or `B → X …` with `X` the type. The occurrence may well be strictly positive: antt has no positivity checker and goes by that form alone");
            [only] => one(to, only),
            around,
            Around::Data {
            Around::Definition { named } => {
            Around::ExtensionType | Around::Subtype => {}
            Around::Pair | Around::Record { .. } => {
            Around::Variable => {
            declared,
            many => {
            to.words("`").name(item).words("`");
            written,
            }
            }
            }
            }
            }
            } => {
        around: Around,
        constructors: Vec<NamedItem>,
        declared: Declared,
        let Finding::InsideAnotherType {
        let one = |to: &mut Wording, item: &NamedItem| {
        match around {
        match self.0.as_slice() {
        named: NamedItem,
        to.words("nested recursion is not supported: here ")
        written: Quoted,
        }
        }
        } = self;
        };
    /// a cubical subtype: no way round is known
    /// a data type
    /// a definition, which antt does not look through here
    /// A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed by: `node : List T → T`.
    /// a pair type, `A × B`
    /// a record type that has a name
    /// a variable: there is no way round
    /// an extension type: no way round is known
    Data {
    Definition { named: NamedItem },
    ExtensionType,
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    InsideAnotherType = "nested-recursion" {
    Pair,
    Record { named: NamedItem },
    Subtype,
    Variable,
    }
    }
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NestedRecursion`: a type being declared stands inside another type in a field of its own constructor.
/// The types that the declaration, or its `mutual` block, declares. (They are not admitted yet, and have no whole name so far: `whole()` is `None`.)
/// What is found.
/// What stands around the type being declared, which decides what the advice says.
impl Worded for Declared {
impl Worded for Finding {
pub enum Around {
pub enum Finding in NestedRecursion {
pub struct Declared(pub Vec<NamedItem>);
shaped! {
shaped! {
shaped! {
use super::{NamedItem, Quoted, Worded, Wording};
}
}
}
}
}
}
}
