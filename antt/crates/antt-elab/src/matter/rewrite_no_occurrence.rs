// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `RewriteNoOccurrence`: `rw` or `simp` finds nothing to rewrite, or cannot open the calls of a definition that its list names.

use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in RewriteNoOccurrence {
    /// The list names an axiom, whose calls cannot be opened: it has no body.
    AxiomToOpen = "axiom-to-open" {
        /// (`whole()` is `None`: to read the kernel's declaration for it here would add a read to the checked file.)
        axiom: NamedItem,
    },
    /// The list names an abstract definition that does not unfold where the tactic stands.
    DefinitionToOpenDoesNotUnfoldHere = "definition-to-open-does-not-unfold-here" {
        definition: NamedItem,
        /// The tactic stands where nothing unfolds: in a declaration's own signature, in a `data` or `record` declaration, or in the parameters of a `mod _` block. Else it stands
        /// in a function's body; the signature of a `where`-bound function counts as the body around it.
        in_a_signature: bool,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AxiomToOpen { axiom } => {
                to.words("`")
                    .name(axiom)
