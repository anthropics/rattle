// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every item of a kernel session, in terms that antt-elab owns: what a front end reads to work out
//! for itself what rests on what, without naming a field of the kernel's own structs.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "it answers a front end's questions about the kernel's items, between groups or after the end, never inside a group's elaboration"
)]

use std::sync::Arc;

use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::{ConRef, Lit, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use antt_text::hash::Digest;
use antt_text::refusal::Refusal;

use crate::elab::Table;

/// Which kind of item ([`ItemView::kind`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    /// `has_body` is false for a definition admitted by its type alone. antt makes one only under
    /// `--allow-holes`: of a declaration whose body has a hole, and of every member of its `mutual` block.
    /// (It is true for a sealed constant, spec §4.14: its body is the definition that it mentions.)
    Definition {
        has_body: bool,
    },
    /// a data declaration: all the sorts of a `mutual` block are ONE item
    Data,
    Record,
}

/// What the kernel holds of one item, in terms that antt-elab owns: a front end that reads this
/// names no field of the kernel's own structs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemView {
    /// THE ITEM'S IDENTITY: the kernel's name for it, which no other item of the session has. For an
    /// item of a named module it begins with the module's name and a dot: `M.good`. A data
    /// declaration's is its first sort's.
    pub name: Arc<str>,
    pub kind: ItemKind,
    /// the names of every OTHER item that its admitted type and body, or its signature, mention
    /// DIRECTLY, before any closure: the kernel's own list, fixed when the item was prepared
    pub mentions: Vec<Arc<str>>,
}

/// One node of a value ([`KernelItems::value`]). Its parts follow it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Datum {
    /// a constructor, by the kernel's name for it, with so many fields
    Constructor { name: Arc<str>, fields: u32 },
    /// a record or a tuple, with a part for each label
    Record { labels: Vec<Arc<str>> },
    /// A literal of a native extension, in the extension's own form: of `nat`, the number's bytes, the least first, with no zero at the end.
    Literal {
        extension: &'static str,
        bytes: Arc<[u8]>,
    },
}

/// The term that `data` spells, each part written once. `cons`: its constructors, in their order.
fn term_of(g: &Globals, data: &[Datum], mut cons: Vec<ConRef>) -> TmId {
    // (from the end, so that a node finds its parts made, the first one last)
    let (ts, mut made, mut once) = (g.terms(), Vec::new(), crate::hash::Map::new());
    for it in data.iter().rev() {
        let (mut con, mut labels, mut lit, mut many) = (None, Vec::new(), None, 0);
        match it {
            Datum::Constructor { fields, .. } => (con, many) = (cons.pop(), *fields as usize),
            Datum::Record { labels: all } => {
                (labels, many) = (Vec::from_iter(all.iter().map(|it| ts.name(it))), all.len())
            }
            Datum::Literal { extension, bytes } => {
                let (ext, bytes) = (g.natives().registry().get(extension), bytes.clone());
                let ext = ext.expect("enabled").0;
                lit = Some(ts.lit(Lit { ext, bytes }).0);
            }
        }
        let parts = Vec::from_iter((0..many).map(|_| made.pop().expect("its parts follow it")));
        let term = once.entry((con, lit, labels, parts));
        made.push(*term.or_insert_with_key(|(con, lit, labels, parts)| {
            ts.add(match (con, lit) {
                (Some(con), _) => Tm::Con(*con, ts.args(parts)),
                (_, Some(lit)) => Tm::Lit(*lit),
                _ => {
                    let fields = labels.iter().copied().zip(parts.iter().copied());
                    Tm::Rec(ts.fields(&Vec::from_iter(fields)))
                }
            })
        }));
    }
    assert!(made.len() == 1 && cons.is_empty(), "the data of one value");
    made[0]
}

/// EVERY item of a kernel session, whether or not a report declares it: the prelude's, an imported
/// module's, a declaration's auxiliaries, and the definitions generated under a data type's or a
/// record's name. [`crate::session::entry::Entry::kernel`] gives it at any time and
/// [`crate::session::entry::Finished::kernel`] after the module's end; [`KernelItems::of`] makes it of
/// any session's `Globals`.
#[derive(Clone, Copy)]
pub struct KernelItems<'a>(&'a Globals);

impl<'a> KernelItems<'a> {
    pub fn of(globals: &'a Globals) -> Self {
        KernelItems(globals)
    }

    /// The kernel's name for `item`: `None` if the session has no such item.
    pub(crate) fn name_of(self, item: ItemRef) -> Option<&'a Arc<str>> {
        self.0.items().name_of(item)
    }

    /// (No mention is dropped for want of a name: the kernel refuses a term that names an item which it
    /// does not hold, and a data declaration with no sort.)
    fn view(self, item: ItemRef) -> Option<ItemView> {
        let (kind, mentions) = match item {
            ItemRef::Def(id) => {
                let d = self.0.def(id)?;
                let has_body = !d.body.is_assumed();
                (ItemKind::Definition { has_body }, &d.mentions)
            }
            ItemRef::Data(id) => (ItemKind::Data, &self.0.data(id)?.mentions),
            ItemRef::Record(id) => (ItemKind::Record, &self.0.record(id)?.mentions),
        };
