







                        .term(record)
                        .words("`")
                        .words("The first that it did not enter is `")
                        .words(after);
                    "It does not enter a record with a type in it, nor all records above `Type 0` if they are many; here not `",
                    .number(*most)
                    .number(u64::from(*deep))
                    .number(u64::from(*most))
                    .words(" deep, and counts those with labels and no name apart")
                    .words(" records that have a field, at most ")
                    .words(" steps of computing")
                    .words("It did not look at every field: it enters at most ")
                    .words("It did not look at every field: to see which of them are records took more than ")
                    .words(after);
                    .words(after);
                    1 => ", which does not unfold here",
                    _ => ", which do not unfold here",
                    to.words("`").name(name).words("`");
                    to.words(before)
                )
                .list(&self.sealed, ", ", |to, name| {
                .term(field)
                .words(
                .words("`: list the fact that is needed from there")
                .words("It could not look into what is stated by ")
                .words(after);
                .words(after);
                .words(match self.sealed.len() {
                deep,
                first_not_entered,
                if let Some(record) = first_not_entered {
                most,
                to.words(before)
                to.words(before)
                }
                })
                })
            None => {}
            Some(CutAt::Records {
            Some(CutAt::Steps { most }) => {
            to.words(before)
            to.words(before)
            }
            }
            }) => {
        /// the first record that this bound kept the walk from entering
        deep: u32,
        first_not_entered: Option<ShownTerm>,
        if !self.sealed.is_empty() {
        if let Some(field) = &self.above_type_0 {
        match &self.bound {
        most: u32,
        self.say(to, " ", ".");
        to.words(". The field `").name(&self.field);
        to.words("` is private to another module, so this call cannot build that record from its fields: a lemma of that module may prove it, or mark the field `pub`");
        to.words("` of the record `").name(&self.record);
        }
        }
        }
    /// any sentence may be the last can open each with a full stop, and end in none.
    /// it enters so many records that have a field at most, and as many with labels and no name, and goes so deep at most
    /// Its sentences, at most four, with `before` in front of each and `after` behind it: a sentence here has no space before it and no full stop after it. So a finding in which
    /// the bound for which the walk left fields out, if it met one
    /// The first few abstract definitions of which the type of a root or of a field is a call where the tactic's call stands: such a type may hide a record.
    /// the first field that was not entered because its type is a record with a type in it, or one of too many above `Type 0`
    /// the first such field
    /// there are more such definitions than those. (No word says so.)
    /// to see which fields are records took more steps of computing than so many
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    pub above_type_0: Option<ShownTerm>,
    pub and_more_sealed: bool,
    pub bound: Option<CutAt>,
    pub field: NamedItem,
    pub record: NamedItem,
    pub sealed: Vec<NamedItem>,
    pub(crate) fn say(&self, to: &mut Wording, before: &'static str, after: &'static str) {
    Records {
    Steps { most: u64 },
    }
    }
    }
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is found of a hypothesis's fields, as data and in words.
/// A goal, or a part of one, is a record with a field that is private to another module: the call cannot build it from its fields.
/// The bound for which a walk over the fields of records left fields out.
/// What a walk over the fields of records could not look into. A clause of a tactic's finding: it says nothing where there is nothing to say.
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
impl NotLookedInto {
impl Worded for NotLookedInto {
impl Worded for Shut {
pub enum CutAt {
pub struct NotLookedInto {
pub struct Shut {
use super::*;
}
}
}
}
}
}
}
}
}
