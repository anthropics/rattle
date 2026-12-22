



                        .name(definition)
                        .name(definition)
                        .name(definition)
                        .words("` and in those below it, and everywhere if `")
                        .words("` is marked `unfoldable`; elsewhere, rewrite by the lemmas that its module proves of it"),
                        .words("`'s module proves of it"),
                        .words("a signature is read with nothing unfolded, whatever the `unfolding` line under it says: rewrite by the lemmas that `")
                        .words("name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it (in a `mutual` block: first inside the block). That is allowed in the module that declares `")
                    .advice()
                    .advice();
                    .name(axiom)
                    .name(axiom)
                    .name(definition)
                    .words("` does not unfold here, so its calls cannot be opened")
                    .words("` is an axiom, which has no body, so its calls cannot be opened")
                    .words("` out of the list. To rewrite its calls, list an equation that is stated of it");
                    .words("take `")
                    false => to
                    true => to
                definition,
                in_a_signature,
                match in_a_signature {
                to.words("`")
                to.words("`")
                };
            Finding::AxiomToOpen { axiom } => {
            Finding::DefinitionToOpenDoesNotUnfoldHere {
            }
            }
            } => {
        /// (`whole()` is `None`: to read the kernel's declaration for it here would add a read to the checked file.)
        /// in a function's body; the signature of a `where`-bound function counts as the body around it.
        /// The tactic stands where nothing unfolds: in a declaration's own signature, in a `data` or `record` declaration, or in the parameters of a `mod _` block. Else it stands
        axiom: NamedItem,
        definition: NamedItem,
        in_a_signature: bool,
        match self {
        }
    /// The list names an abstract definition that does not unfold where the tactic stands.
    /// The list names an axiom, whose calls cannot be opened: it has no body.
    AxiomToOpen = "axiom-to-open" {
    DefinitionToOpenDoesNotUnfoldHere = "definition-to-open-does-not-unfold-here" {
    fn word(&self, to: &mut Wording) {
    }
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `RewriteNoOccurrence`: `rw` or `simp` finds nothing to rewrite, or cannot open the calls of a definition that its list names.
/// What is found.
impl Worded for Finding {
pub enum Finding in RewriteNoOccurrence {
shaped! {
use super::{NamedItem, Worded, Wording};
}
}
}
