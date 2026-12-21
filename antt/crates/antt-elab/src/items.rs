

















                        cons.push(con);
                        Datum::Constructor { name, fields }
                        Datum::Literal { extension, bytes }
                        Datum::Record { labels }
                        let (con, fields) = (r.con(con), parts.len() as u32);
                        let (extension, bytes) = r.payload(v);
                        let labels = labels.map(|&it| r.m.text_of(it).into()).collect();
                        let labels = r.m.terms.labels(labels).iter();
                        let name = g.data(con.data)?.cons[con.con as usize].name.clone();
                        todo.extend(parts.iter().rev());
                        todo.extend(parts.iter().rev());
                    _ => return None,
                    _ if Machine::is_literal(v) => {
                    let fields = labels.iter().copied().zip(parts.iter().copied());
                    Tm::Rec(ts.fields(&Vec::from_iter(fields)))
                    View::Con(con, parts) => {
                    View::Rec(labels, parts) => {
                    }
                    }
                    }
                (_, Some(lit)) => Tm::Lit(*lit),
                (ItemKind::Definition { has_body }, &d.mentions)
                (labels, many) = (Vec::from_iter(all.iter().map(|it| ts.name(it))), all.len())
                (r.m).holds_beside(size_of::<Datum>() + size_of::<Val>() + 16);
                (Some(con), _) => Tm::Con(*con, ts.args(parts)),
                .collect(),
                .filter_map(|r| self.name_of(*r).cloned())
                .iter()
                // (its entry, its place on the work list and its label: what is shared is listed at each use)
                _ => {
                all.push(match r.m.view(v) {
                continue;
                DataName::Record(r) => ItemRef::Record(r),
                DataName::Sort(s) => ItemRef::Data(s.data),
                let (ext, bytes) = (g.natives().registry().get(extension), bytes.clone());
                let d = self.0.def(id)?;
                let ext = ext.expect("enabled").0;
                let has_body = !d.body.is_assumed();
                let v = r.datum(v)?;
                lit = Some(ts.lit(Lit { ext, bytes }).0);
                r.m.meter.tick_steps(1);
                return None;
                }
                });
            antt_text::session::not_computed("its value", stack, why)
            Datum::Constructor { fields, .. } => (con, many) = (cons.pop(), *fields as usize),
            Datum::Literal { extension, bytes } => {
            Datum::Record { labels: all } => {
            if matches!(it, ItemRef::Def(d) if self.0.def(d)?.body == DefBody::Withheld) {
            if table.rests().get(it).is_some() || !seen.insert(it) {
            ItemRef::Data(id) => (ItemKind::Data, &self.0.data(id)?.mentions),
            ItemRef::Def(id) => {
            ItemRef::Record(id) => (ItemKind::Record, &self.0.record(id)?.mentions),
            kind,
            let (mut all, mut cons) = (Vec::new(), Vec::new());
            let at = r.holding(&symbols);
            let mut todo = vec![r.eval(at, body)];
            let term = term_of(g, &all, cons);
            let why = format!("no admitted definition named `{name}` has a body");
            let why = format!("the value of `{name}` has a part that is no data");
            let why = format!("the value of `{name}` needs a body that was not loaded");
            let why = Refusal::of_words(antt_terms::globals::limit_error(met));
            mentions: mentions
            name: self.name_of(item)?.clone(),
            None => match self.0.lookup_data(name)? {
            r.m.computes_at_length = true;
            Refusal::new(ErrorKind::NotYetSupported, why)
            Refusal::new(ErrorKind::ResourceLimit, why)
            return Err(Refusal::new(ErrorKind::UnknownDefinition, why));
            Some((all, term))
            Some(d) => ItemRef::Def(d),
            todo.extend(self.0.mentions_of(it));
            ts.add(match (con, lit) {
            while let Some(v) = todo.pop() {
            || (g.lookup(name)).and_then(|d| Some((d, crate::session::looked_at(g, d)?)));
            }
            }
            }
            }
            }
            }
            })
            },
        bytes: Arc<[u8]>,
        crate::session::confirmed(g, d, term, "its value")?;
        crate::values::has_a_kernel(self.0)?;
        extension: &'static str,
        has_body: bool,
        KernelItems(globals)
        let (all, term) = walked.map_err(at_a_limit)?.ok_or_else(|| {
        let (g, stack) = (self.0, self.0.limits().stack);
        let (kind, mentions) = match item {
        let (mut con, mut labels, mut lit, mut many) = (None, Vec::new(), None, 0);
        let (mut todo, mut seen) = (vec![of], crate::hash::Set::new());
        let _region = g.terms().scratch_unless_open();
        let at_a_limit = |met| {
        let found = antt_terms::store::catch_resource_limit(looked_at).map_err(not_loaded)?;
        let looked_at =
        let not_loaded = |_| {
        let of = (self.item(name)).filter(|_| !table.rests().over_interfaces())?;
        let parts = Vec::from_iter((0..many).map(|_| made.pop().expect("its parts follow it")));
        let Some((d, (body, _, symbols))) = found else {
        let term = once.entry((con, lit, labels, parts));
        let walked = crate::values::over_the_items(g, g.limits(), |r| {
        made.push(*term.or_insert_with_key(|(con, lit, labels, parts)| {
        match it {
        Ok(all)
        self.0.item_refs().filter_map(move |r| self.view(r))
        self.0.items().name_of(item)
        self.view(self.item(name)?)
        Some(crate::carried::whole(self.0, table, of))
        Some(ItemView {
        Some(match self.0.lookup(name) {
        use antt_terms::globals::DataName;
        use antt_values::{Machine, Val, View};
        while let Some(it) = todo.pop() {
        }
        }
        })
        })
        }));
        });
        })?;
        };
        };
        };
        };
    // (from the end, so that a node finds its parts made, the first one last)
    ///
    ///
    /// # Errors
    /// (It is true for a sealed constant, spec §4.14: its body is the definition that it mentions.)
    /// (No mention is dropped for want of a name: the kernel refuses a term that names an item which it
    /// `--allow-holes`: of a declaration whose body has a hole, and of every member of its `mutual` block.
    /// `has_body` is false for a definition admitted by its type alone. antt makes one only under
    /// `Internal`: the kernel finds another value; the kind of its refusal, if it cannot type this one.
    /// `None`: there is no such item, or a body beneath it was not loaded and nothing stands for it, as in a session over an interface.
    /// `UnknownDefinition`: there is no such definition, or it has no body. `ResourceLimit`: a limit was met, or a body that it needs was not loaded. `NotYetSupported`: a part is no data, such as a
    /// a constructor, by the kernel's name for it, with so many fields
    /// a data declaration: all the sorts of a `mutual` block are ONE item
    /// A literal of a native extension, in the extension's own form: of `nat`, the number's bytes, the least first, with no zero at the end.
    /// a record or a tuple, with a part for each label
    /// a renamed binder moves it. For a body that a lower step of a build withheld, that step's hash stands.
    /// declaration's is its first sort's.
    /// declarations, then the records.
    /// DIRECTLY, before any closure: the kernel's own list, fixed when the item was prepared
    /// does not hold, and a data declaration with no sort.)
    /// Every item: the definitions in the order in which the kernel took them, then the data
    /// function, a type, a path, or a term that is stuck on an axiom. So a field that holds such a proof refuses the whole value. Or the session has no kernel.
    /// however it was made. Call it on the kernel's large stack.
    /// It leans on the kernel's giving no name twice: a definition, a sort or a record may not take a
    /// item of a named module it begins with the module's name and a dot: `M.good`. A data
    /// name that any of those, or a constructor, has (`Globals::name_taken`). The name is asked of
    /// nothing: a constructor counts as its data declaration.
    /// One hash of the item `name` ([`Self::named`]) and of all that it mentions, directly or not, types and bodies. `table` is the same
    /// session's. Within one build of antt, equal hashes mean the same terms under the same names all the way down. It is no test of conversion:
    /// sort of the name (its view's `name` is then the FIRST sort's). A constructor's name finds
    /// The elaborator computes it, under the session's limits, and the kernel confirms that the definition equals it; nothing is admitted by that. A native number, character or text is a literal,
    /// The item with this kernel name: a definition, a record, or the data declaration that has a
    /// THE ITEM'S IDENTITY: the kernel's name for it, which no other item of the session has. For an
    /// The kernel's name for `item`: `None` if the session has no such item.
    /// the names of every OTHER item that its admitted type and body, or its signature, mention
    /// THIS session: another answers for its own item of the name.
    /// What the definition `name` computes to, as data: each node before its parts, which stand in their order. Every definition unfolds, as for `antt nf`, whoever may unfold it in a proof.
    assert!(made.len() == 1 && cons.is_empty(), "the data of one value");
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    Constructor { name: Arc<str>, fields: u32 },
    Data,
    Definition {
    fn item(self, name: &str) -> Option<ItemRef> {
    fn view(self, item: ItemRef) -> Option<ItemView> {
    for it in data.iter().rev() {
    let (ts, mut made, mut once) = (g.terms(), Vec::new(), crate::hash::Map::new());
    Literal {
    made[0]
    pub fn all(self) -> impl Iterator<Item = ItemView> + 'a {
    pub fn hash_of_all_beneath(self, table: &Table, name: &str) -> Option<Digest> {
    pub fn named(self, name: &str) -> Option<ItemView> {
    pub fn of(globals: &'a Globals) -> Self {
    pub fn value(self, name: &str) -> Result<Vec<Datum>, Refusal> {
    pub kind: ItemKind,
    pub mentions: Vec<Arc<str>>,
    pub name: Arc<str>,
    pub(crate) fn name_of(self, item: ItemRef) -> Option<&'a Arc<str>> {
    reason = "it answers a front end's questions about the kernel's items, between groups or after the end, never inside a group's elaboration"
    Record { labels: Vec<Arc<str>> },
    Record,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
#![allow(
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Every item of a kernel session, in terms that antt-elab owns: what a front end reads to work out
//! for itself what rests on what, without naming a field of the kernel's own structs.
/// [`crate::session::entry::Finished::kernel`] after the module's end; [`KernelItems::of`] makes it of
/// any session's `Globals`.
/// EVERY item of a kernel session, whether or not a report declares it: the prelude's, an imported
/// module's, a declaration's auxiliaries, and the definitions generated under a data type's or a
/// names no field of the kernel's own structs.
/// One node of a value ([`KernelItems::value`]). Its parts follow it.
/// record's name. [`crate::session::entry::Entry::kernel`] gives it at any time and
/// The term that `data` spells, each part written once. `cons`: its constructors, in their order.
/// What the kernel holds of one item, in terms that antt-elab owns: a front end that reads this
/// Which kind of item ([`ItemView::kind`]).
fn term_of(g: &Globals, data: &[Datum], mut cons: Vec<ConRef>) -> TmId {
impl<'a> KernelItems<'a> {
pub enum Datum {
pub enum ItemKind {
pub struct ItemView {
pub struct KernelItems<'a>(&'a Globals);
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::{ConRef, Lit, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use antt_text::hash::Digest;
use antt_text::refusal::Refusal;
use crate::elab::Table;
use std::sync::Arc;
}
}
}
}
}
