



                    .name(entry)
                    .name(ruleset)
                    .name(set)
                    .words(" constructors in scope here share this name, and an entry of a `ruleset` names one item. Say which is meant: write it behind the name of its data type, as `ℕ.zero` is written");
                    .words("` is a `ruleset` or `instances`, a name for a list, and no term: the one stands only as an entry of the list of a tactic's call or of another set, the other on a `use` line or in another such set");
                    .words("` is a set; mark its members where it is declared");
                    .words("` is none of these");
                to.number(data_types.len() as u64)
                to.words("`")
                to.words("`←` marks one equation, and `")
                to.words("`←` stands only before an equation in the list of `rw`, as in `rw (e₁, ← e₂) t`");
                to.words("a `ruleset` lists lemmas, constructors, definitions to open and other sets, and `")
                to.words("a `ruleset` lists the bare names of declared lemmas, of constructors, of definitions to open and of other sets, and this entry is none of those. An applied lemma, a hypothesis, or a name that `open` brings in is written in the form's own list, beside the set");
                to.words("a set's name stands only in the list of a tactic's call: it is no term");
            Finding::BackOnASetInARuleset { set } => {
            Finding::BackOutsideAList => {
            Finding::NameOfASetAsATerm => {
            Finding::RulesetAsATerm { ruleset } => {
            Finding::RulesetEntryIsNoBareName { .. } => {
            Finding::RulesetEntryOfAKindThatNoRulesetLists { entry, .. } => {
            Finding::RulesetEntrySharedByConstructors { data_types, .. } => {
            }
            }
            }
            }
            }
            }
            }
        /// it stands under `←`
        /// it stands under `←`
        /// it stands under `←`
        /// The data types whose constructors share it, in the order in which the scope checker found them. (By their bare names so far: two types of one spelling, of two modules, read alike.)
        /// the name that they share
        back: bool,
        back: bool,
        back: bool,
        data_types: Vec<NamedItem>,
        entry: Box<NamedItem>,
        entry: Box<NamedItem>,
        match self {
        }
    /// `← e` stands where a term is read, outside the list of a tactic's call.
    /// A set's name, brought in as its members, stands where a term is read. (Not met: a list is no argument that can be elaborated, only its entries are.)
    /// An entry of a `ruleset` is a name that several constructors in scope share.
    /// An entry of a `ruleset` is another set under `←`.
    /// An entry of a `ruleset` is no bare name: an applied lemma, a hypothesis, a name that `open` brings in.
    /// An entry of a `ruleset` names what is no lemma, constructor, definition or set: a data type, a record, a field.
    /// The name of a `ruleset` stands where a term is read.
    BackOnASetInARuleset = "back-on-a-set-in-a-ruleset" { set: Box<NamedItem> },
    BackOutsideAList = "back-outside-a-list",
    fn word(&self, to: &mut Wording) {
    NameOfASetAsATerm = "name-of-a-set-as-a-term",
    RulesetAsATerm = "ruleset-as-a-term" { ruleset: NamedItem },
    RulesetEntryIsNoBareName = "ruleset-entry-is-no-bare-name" {
    RulesetEntryOfAKindThatNoRulesetLists = "ruleset-entry-of-a-kind-that-no-ruleset-lists" {
    RulesetEntrySharedByConstructors = "ruleset-entry-shared-by-constructors" {
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `RewriteNeedsPath`: a tactic's list, or a `ruleset`'s, holds what it cannot hold, or what only such a list can hold stands somewhere else.
/// What is found.
impl Worded for Finding {
pub enum Finding in RewriteNeedsPath {
shaped! {
use super::{NamedItem, Worded, Wording};
}
}
}
