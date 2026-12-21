// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Entering a group's rows and auxiliary definitions, and what the scope checker asks of the session.

use super::*;
use crate::scope::HeldAs;

/// [`Elaborating::items_passed_on`]
pub(super) type PassedOn = (
    Vec<antt_terms::globals::ItemRef>,
    Vec<std::sync::Arc<str>>,
    Vec<usize>,
);

impl Elaborating {
    /// What stands for a line on an auxiliary definition until it is printed ([`AuxReport`]).
    pub(super) fn unprinted(&self) -> Words {
        match self.group_is_built {
            true => AuxReport::BUILT.into(),
            false => "".into(),
        }
    }

    /// Under [`CheckOptions::for_a_report`]: prints the empty lines of `all`, for a reader at `place`. Called where no record takes them: after the group's record is made, or of
    /// a declaration that the kernel has refused.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "for lines that are shown: nothing that is saved goes by them"
    )]
    #[inline(never)]
    pub(super) fn print_the_auxiliaries<'r>(
        &self,
        all: impl Iterator<Item = &'r mut AuxReport>,
        place: impl FnOnce() -> crate::elab::Place,
    ) {
        use antt_terms::globals::DefBody;
        if self.block_uses.is_none() {
            return;
        }
        let (globals, place, unlisted) = (&self.globals, place(), Default::default());
        let reader = Reader::Of(&self.table, Some((&unlisted, &place)));
        for it in all.filter(|it| it.ty.is_empty()) {
            let Some(def) = globals.lookup(&it.name).and_then(|d| globals.def(d)) else {
                it.ty = "(not printed: its declaration was refused)".into();
                continue;
            };
            let stack = globals.limits().stack;
            #[cfg(test)]
            let stack = match self.cx().faulted(FaultAt::AuxiliaryLines, &it.name) {
                true => antt_terms::StackBudget::at_thread_entry(2 << 20),
                false => stack,
            };
            let line = |t| -> Words {
                let most = crate::report::SHOWN_CAP;
                if crate::elab::termmap::size_at_most(globals.terms(), t, most).is_none() {
                    return "(not printed: it has more than 4,096 nodes; `antt print` shows it)"
                        .into();
                }
                let levels = def.level_names.to_vec();
                let print = || printed_line(globals, stack, reader, levels, t);
                self.table.with_the_watch_set_aside(print).into()
            };
            it.ty = line(def.ty);
            if let (true, DefBody::Checked(body)) = (it.body.is_empty(), def.body) {
                it.body = line(body);
            }
        }
    }
}

/// [`Global::lends`] of the name `tok`, which `group` declares.
pub(super) fn lent_through(tk: Toks<'_>, group: &Scoped, tok: TokIx) -> Vec<crate::elab::Listed> {
    let ScopedKind::Record(r) = &group.kind else {
        return Vec::new();
    };
    let lines = r.fields.iter().zip(&r.field_opened);
    let own = lines.filter_map(|((field, _), line)| line.as_ref().filter(|_| *field == tok));
    let text = |tok: &TokIx| tk.text(*tok).to_string();
    let listed = |(n, fixity): (&crate::scope::OpenedName, &_)| crate::elab::Listed {
        name: text(&n.name),
        way: n.under.iter().chain([&n.field]).map(text).collect(),
        fixity: *fixity,
    };
    (own.flat_map(|line| line.names.iter().zip(&line.fixities))
        .map(listed))
    .collect()
}

/// A group's key, the rows that it refers to and its extent, or why it has no key ([`Elaborating::key_of`]).
pub(super) type Keyed = Result<crate::incr::key::KeyParts, crate::incr::key::NoKey>;

type Entered = Result<Vec<(TokIx, GlobalId)>, ScopeError>;

impl Elaborating {
    /// In a check that loads by need: the kernel items that these rows wait for enter, with all that they need, and the rows are settled
    /// (`crate::by_need::Loader::enter`). To be called where no group of the kernel's is open. If something does not come, that is
    /// noted, and the loop ends ([`Elaborating::not_entered`]).
    pub(super) fn enter_the_rows(&mut self, rows: &[GlobalId], scope: Option<&mut GlobalTable>) {
        let table = &self.table;
        let wanted = (rows.iter())
            .filter_map(|g| match table.whether_it_waits_or_not(*g).kernel {
                KernelRef::Waiting(n) => Some(table.waiting(n).item),
                _ => None,
            })
            .collect();
        self.enter(wanted, scope);
    }

    /// [`Self::enter_the_rows`], of the definitions that the reads of the record under `key` name, if the session has such a record. It is judged by what the
    /// kernel holds of them (`crate::incr::first_stale_read`), and its items mention them.
    /// It returns the names of those whose bodies were read.
    fn enter_what_its_record_read(
        &mut self,
        key: crate::records::RecordKey,
        scope: &mut GlobalTable,
    ) -> Vec<std::sync::Arc<str>> {
        use crate::records::ReadKind::{Body, Entails, Iface, Standing};
        let Some(record) = self.pack.as_ref().and_then(|pf| pf.pack.peek(&key)) else {
            return Vec::new();
        };
        let bodies = (record.reads.iter().filter(|r| r.kind == Body))
            .map(|r| r.name.clone())
            .collect();
        // (first the unopened modules in which a name that was read can lie)
        let words = (record.reads.iter()).flat_map(|r| r.name.split(' '));
        let late: Vec<usize> =
            (words.filter_map(|name| self.table.by_need().late_owner(name))).collect();
        if !late.is_empty() || self.table.a_load_is_unpublished() {
            self.load(Some(&mut *scope), |loader, g, table, rows| {
                loader.enter_and_open(g, table, (Vec::new(), late), rows)
            });
        }
        let record = (self.pack.as_ref().and_then(|pf| pf.pack.peek(&key))).expect("just seen");
        let by_need = self.table.by_need();
        let named = (record.reads.iter()).flat_map(|r| match r.kind {
            Iface | Body | Entails => vec![&*r.name],
            Standing => r.name.split(' ').collect(),
            _ => Vec::new(),
        });
        let wanted = named
            .filter_map(|name| by_need.named(name))
            .filter(|item| !by_need.has_entered(*item))
            .collect();
        drop(by_need);
        self.enter(wanted, Some(scope));
        bodies
    }

    /// The items of other modules that the `pub` rows of `own`, the module's own table, pass on, and those that list the arguments which such rows pass. They have entered.
    /// With a `scope`, those of [`Self::waiting_on_no_axiom`] have not, and are given apart, by their names. Last, for each item the index of the sort that its row names, or 0.
    #[expect(
        clippy::disallowed_fields,
        reason = "the table is the module's own, and its file has a read of what each of these items rests on"
    )]
    pub(super) fn items_passed_on(
        &mut self,
        own: &crate::scope::ModuleExports,
        scope: Option<&mut GlobalTable>,
    ) -> PassedOn {
        use antt_terms::globals::ItemRef;
        let names = || (own.and_its_blocks().flat_map(|it| it.names.iter())).filter(|i| i.public);
        let modules =
            (own.and_its_blocks().flat_map(|it| it.modules.iter())).filter(|row| row.public);
        let passes = (names().map(|i| &i.passes)).chain(modules.map(|row| &row.table.taken_at));
        let lines = passes.flat_map(|it| it.rows().map(GlobalId));
        let mut rows: Vec<GlobalId> = (names().map(|i| i.global).chain(lines))
            .filter(|g| self.table.whether_it_waits_or_not(*g).site.file != self.file)
            .collect();
        let left = match scope {
            Some(_) => self.waiting_on_no_axiom(&mut rows),
            None => Vec::new(),
        };
        self.enter_the_rows(&rows, scope);
        let (entered, sorts) = (rows.iter())
            .filter_map(|g| match self.table.whether_it_waits_or_not(*g).kernel {
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                    Some((ItemRef::Def(d), 0))
                }
                KernelRef::Sort(s) => Some((ItemRef::Data(s.data), s.sort as usize)),
                KernelRef::Con(c) => Some((ItemRef::Data(c.data), 0)),
                KernelRef::Record(r) => Some((ItemRef::Record(r), 0)),
                KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
                // (it did not come, and the check starts over)
                KernelRef::Waiting(_) => None,
            })
            .unzip();
        (entered, left, sorts)
    }

    /// The names of the definitions among `rows` that wait, and of which their file says that they rest on no axiom. They are taken out of `rows`.
    fn waiting_on_no_axiom(&self, rows: &mut Vec<GlobalId>) -> Vec<std::sync::Arc<str>> {
        let waits = |g: GlobalId| match self.table.whether_it_waits_or_not(g).kernel {
            KernelRef::Waiting(n) => Some(self.table.waiting(n)),
            _ => None,
        };
        let stays = |g| waits(g).filter(|it| self.table.by_need().rests_on_nothing(it.item.0));
        let names = rows
            .iter()
            .filter_map(|g| Some(stays(*g)?.name.clone()))
            .collect();
        rows.retain(|g| stays(*g).is_none());
        names
    }

    /// The bodies come that a group can look through which unfolds `rows`, and those of the definitions `named` (`crate::by_need::Loader::open_under`). As [`Self::enter_the_rows`].
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: it finds the items whose bodies it loads"
    )]
    pub(super) fn open_under(
        &mut self,
        (rows, named): (&[GlobalId], &[std::sync::Arc<str>]),
        scope: Option<&mut GlobalTable>,
    ) {
        let sealed: Vec<_> = (rows.iter())
            .filter_map(|g| self.table.whether_it_waits_or_not(*g).opens_by())
            .collect();
        let named: Vec<_> = (named.iter().filter_map(|n| self.globals.lookup(n))).collect();
        if !(sealed.is_empty() && named.is_empty()) && self.loader.is_some() {
            let symbols = crate::by_need::entailed_by(&self.globals, &sealed, &self.table);
            self.load(scope, |loader, g, table, rows| {
                loader.open_under_symbols(g, table, (symbols, &named), rows)
            });
        }
    }

    pub(super) fn enter(&mut self, wanted: Vec<(usize, u32)>, scope: Option<&mut GlobalTable>) {
        if !wanted.is_empty() || self.table.a_load_is_unpublished() {
            self.load(scope, |loader, g, table, rows| {
                loader.enter(g, table, wanted, rows)
            });
        }
    }

    /// Those of `modules` are opened that were left for late. Their tables are among `opened_late` then.
    pub(super) fn open_late(&mut self, modules: Vec<usize>, scope: &mut GlobalTable) {
        self.load(Some(scope), |loader, g, table, rows| {
            loader.enter_and_open(g, table, (Vec::new(), modules), rows)
        });
    }

    /// The members are looked up of the sets among `rows`, and among their members. As [`Self::enter_the_rows`].
    fn takes_the_sets(&mut self, mut rows: Vec<GlobalId>, scope: &mut GlobalTable) {
        while self.not_entered.is_none() {
            let (sets, homes) = self.table.sets_that_wait(rows);
            if sets.is_empty() {
                return;
            }
            self.open_late(homes, scope);
            self.row_index.catch_up(&self.table, &self.globals);
            let found = self
                .table
                .looks_up_the_members(&self.globals, &sets, &self.row_index);
            self.not_entered = self.not_entered.take().or(found.err());
            rows = sets;
        }
    }

    fn load(
        &mut self,
        scope: Option<&mut GlobalTable>,
        load: impl FnOnce(
            &mut crate::by_need::Loader,
            &mut Globals,
            &mut Table,
            crate::by_need::Rows<'_>,
        ) -> Result<(), crate::by_need::NotEntered>,
    ) {
        let Some(lent) = self.loader.as_mut() else {
            return;
        };
        self.table.what_came_stays(&self.globals);
        let came = match lent {
            walks::Lent::Alone(loader) => {
                let rows = scope.map(|scope| (scope, &mut self.row_index, &mut self.opened_late));
                self.table.begins_to_load();
                let came = load(loader, &mut self.globals, &mut self.table, rows);
                self.table.has_loaded();
                loader.given_up = (loader.given_up.take()).or_else(|| came.clone().err());
                came
            }
            walks::Lent::Apart(lent) => {
                let ((loader, for_all), mut scope) = (&mut **lent, scope);
                let own = (self.table).loads_apart(for_all, scope.as_deref_mut());
                let mut index = crate::incr::NameIndex::default();
                let opened = &mut self.opened_late;
                let rows = (scope.as_deref_mut()).map(|scope| (scope, &mut index, opened));
                let came = load(loader, for_all, &mut self.table, rows);
                (self.table).has_loaded_apart(for_all, scope, own);
                loader.given_up = (loader.given_up.take()).or_else(|| came.clone().err());
                self.table.all_is_published(loader);
                came
            }
            walks::Lent::InTurn {
                rack,
                in_hand,
                no_attempt_brings_more,
            } => {
                let (mut loader, mut opened) = rack.take();
                let _held = walks::WhileItIsHeld(rack);
                loader.in_hand(Some(in_hand.0), in_hand.1);
                loader.none_to_be_had = no_attempt_brings_more[1];
                let mut scope = scope;
                let own = (self.table).loads_apart(&self.globals, scope.as_deref_mut());
                let mut index = crate::incr::NameIndex::default();
                let rows = (scope.as_deref_mut()).map(|scope| (scope, &mut index, &mut opened));
                let came = load(&mut loader, &mut self.globals, &mut self.table, rows);
                (self.table).has_loaded_apart(&self.globals, scope, own);
                let came = loader.given_up.take().map_or(came, Err).and_then(|()| {
                    self.table.this_load_is_whole();
                    loader.give_what_is_due(&mut self.globals, &mut self.table)
                });
                loader.given_up = came.clone().err();
                self.table.all_is_published(&loader);
                no_attempt_brings_more[1] = loader.none_to_be_had;
                rack.put(loader, opened);
                came
            }
        };
        self.table.index_data(&self.globals);
        self.table.others_came(&self.globals);
        self.table.number_the_next(&mut self.globals);
        if let Err(why) = came {
            self.not_entered.get_or_insert(why);
        }
    }

    /// The run of `group` asked for a body that had not been loaded, so it counts for nothing, and the check starts over.
    pub(super) fn a_body_was_missed(&mut self, group: &str) {
        // (where no other attempt can bring the body, the group's error stands)
        let alone = |it: &crate::by_need::Loader| {
            (!(it.holds_all_it_can || it.none_to_be_had)).then(|| it.at_turn())
        };
        let at_turn = self.loader.as_ref().and_then(|it| match it {
            walks::Lent::Alone(it) => alone(it),
            walks::Lent::Apart(it) => alone(&it.0),
            walks::Lent::InTurn {
                in_hand,
                no_attempt_brings_more,
                ..
            } => (*no_attempt_brings_more == [false; 2]).then_some(in_hand.0),
        });
        if let (None, Some(at_turn)) = (&self.not_entered, at_turn) {
            let why = format!("{group} asked for a body that had not been loaded");
            self.came_upon = Some(group.to_string());
            self.not_entered = Some((at_turn, crate::artifact::Refused::PartWay(why)));
        }
    }

    /// The name by which the kernel holds what the row `g` stands for. `None` for a row that stands for nothing in the kernel: a set, a
    /// tactic, what was not admitted.
    pub(super) fn whole_name(&self, g: GlobalId) -> Option<String> {
        whole_name(&self.table, &self.globals, g)
    }
}

/// [`Elaborating::whole_name`].
#[expect(
    clippy::disallowed_methods,
    reason = "the kernel's name of what a row denotes that the header brings, or that a module which this one reaches passes on, asked outside any group: it reaches a report only where the display asks how one item is written, which leaves a Brought read in the group's record and a Named read in the module's checked file"
)]
pub(super) fn whole_name(table: &Table, globals: &Globals, g: GlobalId) -> Option<String> {
    if let Some(shelf) = table.common.shelf(g) {
        return Some(shelf.whole_name(g));
    }
    match table.whether_it_waits_or_not(g).kernel {
        KernelRef::Con(c) => {
            (globals.data(c.data)).map(|d| d.cons[c.con as usize].name.to_string())
        }
        KernelRef::Def(_)
        | KernelRef::Sealed(_)
        | KernelRef::Sort(_)
        | KernelRef::Record(_)
        | KernelRef::Field(_)
        | KernelRef::Waiting(_) => Some(crate::incr::stable_name(table, globals, g)),
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
    }
}

/// Whether `first`, the first segment of a qualifier of the header, is spelled as a module that this one reaches is named. The first
/// answer is kept in `kept` ([`Elaborating::qualifiers_like_modules`]), and becomes a read of the module's checked file.
fn qualifier_like_a_module(
    kept: &mut std::collections::BTreeMap<String, bool>,
    table: &Table,
    globals: &Globals,
    first: &str,
) -> bool {
    if let Some(&named) = kept.get(first) {
        return named;
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "asked outside any group: the answer is kept just below, and becomes a read of the module's checked file"
    )]
    let named = table.module_named(globals, first);
    kept.insert(first.to_string(), named);
    named
}

/// What [`Admit::brought`] is told, made into the ways by which a text about the module writes those items ([`Home::ways`]): by the names that the header brings
/// them under, their own or an `as` name, or behind their module's qualifier. An item that the kernel
/// holds no name for stays whole. Of several ways to write one item, the best one that nothing hides at the place counts ([`antt_text::show::Ways`]).
///
/// `table` is set for the module. `like_a_module`: whether the first segment of a qualifier is spelled as a module that this one reaches is named
/// ([`Table::module_named`]).
fn ways_by_the_header(
    table: &Table,
    globals: &Globals,
    names: &[(String, GlobalId)],
    (passes, mut unlisted): NamesPass,
    qualifiers: &[(String, String)],
    like_a_module: &mut dyn FnMut(&str) -> bool,
) -> antt_text::show::Ways {
    use antt_text::show::Start;
    // A whole name begins as its module's name does, and what is not brought is printed whole. Behind a qualifier that is
    // spelled so (`use lib.Low as lib`), `lib.x` could be another item's whole name: such a qualifier is passed over.
    let mut like_a_whole_name = |spelling: &str| {
        let first = antt_text::show::first_name(spelling);
        let named = like_a_module(first);
        named || table.home.prefix.split('.').next() == Some(first)
    };
    // A qualifier stands for its module, and behind it an item of a module below that one is written too. (The rows of the
    // module itself have starts of their own below, for whoever asks with a name alone: `Home::written`.)
    let mut starts: Vec<Start> = Vec::new();
    for (qualifier, module) in qualifiers {
        if !like_a_whole_name(qualifier) {
            starts.push(Start {
                node: module.as_str().into(),
                text: qualifier.as_str().into(),
                module: true,
            });
        }
    }
    let blocks = (qualifiers.iter()).filter(|it| table.is_a_block(&it.1));
    let blocks: crate::hash::TextSet<&str> = blocks.map(|it| &*it.0).collect();
    let operators_names = |g: GlobalId| {
        let bare = |(spelling, of): &&(String, GlobalId)| {
            *of == g && !spelling.contains('.') && spelling.contains(antt_text::atoms::HOLE)
        };
        names.iter().filter(bare).count()
    };
    let mut applied = Vec::new();
    for (spelling, g) in names {
        let Some(whole) = whole_name(table, globals, *g) else {
            continue;
        };
        let stands_for_it = match spelling.rsplit_once('.') {
            // (A name that a line of the header itself brings, the item's own or an `as` name. Not its whole name, as of an item of `Prim`. And of
            // several operators' names for one item only its own: whether a name can be used in operator form is judged name by name, and kept
            // item by item.)
            None => {
                whole != *spelling
                    && (whole.ends_with(&format!(".{spelling}"))
                        || !spelling.contains(antt_text::atoms::HOLE)
                        || operators_names(*g) < 2)
            }
            // (Behind a name for its module, or for one that passes it on, and under its own name there. A row's `as` name in another module's
            // table is not written: the checked file has a read of the item's own name in that table, and none of a spelling that may come:
            // but a file that prints is held to the whole table of a named block, so its `as` names are written, operators' apart.)
            Some((before, own)) => {
                !like_a_whole_name(spelling)
                    && (whole.ends_with(&format!(".{own}"))
                        || blocks.contains(before) && !own.contains(antt_text::atoms::HOLE))
            }
        };
        if stands_for_it {
            let start = Start {
                node: whole.into(),
                text: spelling.as_str().into(),
                module: false,
            };
            let its = passes.binary_search_by(|it| it.0.cmp(spelling));
            let row = table.whether_it_waits_or_not(*g);
            // (a name that lacks a module's arguments fits no term, but a constructor can stand behind it)
            let takes = |it: &crate::ast::Passes| {
                (row.module.take(it) || !it.all_given()) && !matches!(row.kernel, KernelRef::Con(_))
            };
            match its.ok().filter(|at| takes(&passes[*at].1)) {
                Some(at) => applied.push((start, passes[at].1.clone())),
                None => starts.push(start),
            }
        }
    }
    unlisted.retain(|it| !like_a_whole_name(&it.text));
    (antt_text::show::Ways::new(starts).and_at_levels(applied)).and_behind(unlisted)
}

/// [`Admit::names_pass`]
pub(super) type NamesPass = (
    Vec<(String, crate::ast::Passes)>,
    Vec<antt_text::show::Behind>,
);

/// What [`Admit::operators`] is told, put into the home of the module that `table` is set for: a text about the module writes an application of one of these in
/// operator form.
fn operators_by_the_header(
    table: &mut Table,
    globals: &Globals,
    own: &[(String, Option<crate::ast::Fixity>)],
    others: &[(GlobalId, Option<crate::ast::Fixity>)],
) {
    let prefix = table.home.prefix.clone();
    // (sorted by name; of two entries for a name, the first stays)
    let mut operators: std::collections::BTreeMap<std::sync::Arc<str>, _> = Default::default();
    let own = (own.iter()).map(|(spelling, fixity)| (format!("{prefix}{spelling}"), *fixity));
    let others =
        (others.iter()).filter_map(|(g, fixity)| Some((whole_name(table, globals, *g)?, *fixity)));
    for (name, fixity) in own.chain(others) {
        operators.entry(name.into()).or_insert(fixity);
    }
    table.home.fixities = (operators.iter())
        .filter_map(|(name, fixity)| Some((name.clone(), (*fixity)?.for_the_printer())))
        .collect();
    table.home.operators = operators.into_keys().collect();
}

/// Tells `table` what `group`, a group of the module that it is set for, makes of bare names for whatever is printed from here on: the names that it declares
/// ([`Table::group_declares`]), admitted or not, and what the `open` lines above it brought ([`Table::opens_brought`]). All of it is read off the scoped group.
fn names_by_the_group(table: &mut Table, tk: Toks<'_>, group: &Scoped) {
    let mut names = Vec::new();
    bare_names_declared(group, &mut names);
    table.group_declares(names.into_iter().map(|name| tk.bare(name)));
    // (A `mutual` block's members each carry the names that `open` lines brought, the same for all of them.)
    let opened = match &group.kind {
        ScopedKind::Mutual(members) if !members.is_empty() => &members[0].opened,
        _ => &group.opened,
    };
    // (not the blocks' own operators, which stand in the list too: no `open` line brought those)
    let brought = opened.iter().filter(|o| o.by_an_open());
    table.opens_brought(brought.flat_map(|o| {
        o.spellings().map(|it| match o.labels.is_empty() {
            true => antt_text::show::first_name(it),
            false => it,
        })
    }));
    // (A line binds its names after its group is made, so that group's own list lacks them.)
    if let ScopedKind::Open { names, .. } = &group.kind {
        table.opens_brought(names.iter().map(|o| tk.text(o.name)));
    }
}

/// [`Admit::held_as`]. It decides how an item is written, which `Recorder::written` lists with its answer.
#[expect(clippy::disallowed_methods, reason = "as for `whole_name`")]
pub(super) fn held_as(table: &Table, globals: &Globals, g: GlobalId) -> Option<HeldAs> {
    let whole_name = whole_name(table, globals, g)?;
    let (levels, sealed) = match table.common.shelf(g) {
        Some(shelf) => (shelf.levels_of_the_line(g), shelf.is_sealed(g)),
        None => (
            (table.whether_it_waits_or_not(g).module).levels_of_the_line(),
            is_sealed(table, g),
        ),
    };
    Some(HeldAs {
        whole_name,
        levels,
        sealed,
    })
}

fn is_sealed(table: &Table, g: GlobalId) -> bool {
    let row = table.whether_it_waits_or_not(g);
    match row.kernel {
        KernelRef::Waiting(n) => table.waiting(n).sealed || row.kind == GlobalKind::Bundle,
        _ => row.opens_by().is_some(),
    }
}

impl Admit for Elaborating {
    fn brought(
        &mut self,
        names: &[(String, GlobalId)],
        qualifiers: &[(String, String)],
        covered: &[String],
    ) {
        self.covered = covered.to_vec();
        let (table, globals, kept) = (
            &self.table,
            &self.globals,
            &mut self.qualifiers_like_modules,
        );
        let passes = std::mem::take(&mut self.names_pass);
        self.table.home.ways =
            ways_by_the_header(table, globals, names, passes, qualifiers, &mut |first| {
                qualifier_like_a_module(kept, table, globals, first)
            })
            .but_not(covered.iter().map(|text| text.as_str().into()).collect());
        // (BY NEED. How a type of paths is written goes by what the header brings under the bare word `Path`. antt looks that up by its
        // name, in a group that does not say the word too: `Seen::another_path_is_meant`. So it enters before the first group, where what it needs can be opened.)
        self.brought_as_path = (names.iter().filter(|(spelling, _)| spelling == "Path"))
            .map(|(_, g)| *g)
            .collect();
    }

    /// Each is asked about whether or not anything stands behind it, so that the checked file's reads go by the header's text: a file
    /// that is kept while a module behind a qualifier gets its first `pub` row is the file that a fresh check writes.
    fn qualifiers_begin_with(&mut self, heads: &[String]) {
        self.table.header_qualifiers_read(heads);
        for first in heads {
            let kept = &mut self.qualifiers_like_modules;
            qualifier_like_a_module(kept, &self.table, &self.globals, first);
        }
    }

    fn names_pass(
        &mut self,
        names: Vec<(String, crate::ast::Passes)>,
        unlisted: Vec<antt_text::show::Behind>,
    ) {
        self.names_pass = (names, unlisted);
    }

    fn header_brings(&mut self, says: crate::elab::HeaderSays) {
        self.table.header_read(says);
    }

    fn patterns_brought(&mut self, names: Vec<(String, GlobalId)>) {
        // (the words for a missing case read them, in a group that names none)
        self.brought_as_path.extend(names.iter().map(|it| it.1));
        self.table.header_patterns_read(names);
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the names go into the read that a look-up makes"
    )]
    fn instances_brought(
        &mut self,
        brought: Vec<(GlobalId, crate::ast::Passes)>,
        scope: &mut GlobalTable,
    ) {
        self.takes_the_sets(brought.iter().map(|it| it.0).collect(), scope);
        let each = |named: (GlobalId, crate::ast::Passes)| {
            let all = self.instances_named(named.clone(), &Default::default());
            (all.into_iter()).map(move |(g, passes)| (g, (passes, vec![named.clone()])))
        };
        let mut brought = Vec::from_iter(brought.into_iter().flat_map(each));
        brought.sort_by_cached_key(|(g, (passes, _))| {
            let said = self.table.passes_said(&self.globals, passes);
            (self.place_among_instances(*g, passes), said)
        });
        brought.dedup_by(|(g, it), (first, kept)| {
            let same = (*g, &it.0) == (*first, &kept.0);
            kept.1.extend(it.1.iter().filter(|_| same).cloned());
            same
        });
        let instances: Vec<_>;
        (instances, self.instances_pass) = brought.into_iter().unzip();
        // (their items enter the kernel before the first group, as `Path` does)
        self.brought_as_path.extend(&instances);
        let lines = self.instances_pass.iter().flat_map(|it| it.0.rows());
        self.brought_as_path.extend(lines.map(GlobalId));
        self.instances_brought = instances.len();
        self.instances = instances;
        self.instances_read.clear();
    }

    fn takes_names_unlisted(&self) -> bool {
        true
    }

    fn held_as(&self, g: GlobalId) -> Option<HeldAs> {
        held_as(&self.table, &self.globals, g)
    }

    fn is_sealed(&self, g: GlobalId) -> bool {
        is_sealed(&self.table, g)
    }

    fn can_stand_on_a_line(&mut self, names: Vec<(String, crate::scope::OnALine)>) {
        self.sealed_as = Some(names.into());
    }

    fn free_for_a_use_line(&mut self, names: &[String], under_a_name: &[String]) {
        self.free_names = (names.iter().map(|name| (name.clone(), None)))
            .chain((under_a_name.iter()).map(|module| (String::new(), Some(module.clone()))))
            .collect();
    }

    fn the_advised_lines_go_by<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
        for d in &mut self.decls {
            for e in &mut d.errors {
                e.message.spell_the_imports(scope);
            }
            // (the help's lines are written anew when a module comes to stand for another: [`DepGraph::hold_the_advised_use_lines`])
            if let Some(help) = d.unfolding_help.as_deref_mut()
                && let Some(with) = &mut help.with_use_lines
            {
                with.in_the_scope(scope().clone());
                let after = crate::report::unfolding_help_text(help);
                d.says_instead(NoteKind::UnfoldingHelp, &after);
            }
        }
    }

    fn operators(
        &mut self,
        own: &[(String, Option<crate::ast::Fixity>)],
        others: &[(GlobalId, Option<crate::ast::Fixity>)],
    ) {
        operators_by_the_header(&mut self.table, &self.globals, own, others);
    }

    fn rebinds(&mut self, spellings: Vec<String>) {
        self.next_rebinds = spellings;
    }

    fn binds(&mut self, all: crate::elab::Binds) {
        self.next_binds = all;
    }

    fn patterns_read(&mut self, said: Vec<crate::scope::PatternRead>) {
        self.next_patterns_read = said;
    }

    fn blocks_bind(&mut self, spellings: Vec<String>) {
        self.next_blocks_bind = spellings;
    }

    fn refused_the_open(&mut self) -> bool {
        std::mem::take(&mut self.open_refused)
    }

    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
        self.fields_opened.take()
    }

    fn fields_ahead(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        so_far: &Scoped,
    ) -> Option<crate::scope::FieldsOpened> {
        self.admit_kept(tk, scope).ok()?;
        let declared = Declared {
            ahead: true,
            ..Declared::default()
        };
        let reports = self.decls.len();
        self.admit_declared(tk, scope, so_far, &declared).ok()?;
        let errors = self.decls.drain(reports..).flat_map(|d| d.errors);
        let limits: Vec<ElabError> = errors.filter(|e| e.limit.is_some()).collect();
        (limits.iter().flat_map(|e| e.limit)).for_each(|limit| self.feels(limit));
        self.question_met = self.question_met.take().or(limits.into_iter().next());
        self.fields_opened.take()
    }

    fn refused_bodies_stand(&self) -> bool {
        self.allow_holes && !self.group_is_built && self.question_met.is_none()
    }

    fn a_refused_open_binds(&mut self, names: &[&str]) {
        self.table.opens_brought(names.iter().copied());
    }

    fn unscoped(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        file: FileId,
        group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        self.question_met = None;
        // a group that did not scope runs no kernel task
        let mut figs = Figures::default();
        figs.pending.kind = match names.first().map(|(_, k, _)| *k) {
            Some(GlobalKind::Sort | GlobalKind::Con { .. }) => crate::report::DeclKind::Data,
            Some(GlobalKind::Record | GlobalKind::Field { .. }) => crate::report::DeclKind::Record,
            Some(GlobalKind::Set) => crate::report::DeclKind::Set,
            _ => crate::report::DeclKind::Definition,
        };
        // (its names stay bound for the text below, and count for what is printed there: [`Table::group_declares`]. Not a record's fields, which no
        // bare name means)
        let bare = names
            .iter()
            .filter(|(_, kind, _)| !matches!(kind, GlobalKind::Field { .. }));
        (self.table).group_declares(bare.map(|(name, ..)| tk.bare(*name)));
        // the elaborator's halves, Unadmitted, at the ids `enter_unscoped` gave the scope checker's
        let entered = crate::scope::enter_unscoped(tk, scope, file, names);
        for &(_, g) in &entered {
            #[expect(
                clippy::disallowed_methods,
                reason = "of the rows that were just entered for a group that did not scope: the module's own, and the group is refused"
            )]
            let e = scope.get(g);
            #[expect(clippy::disallowed_methods, reason = "as above")]
            let (pattern, instance) = (scope.is_a_pattern(g), scope.is_an_instance(g));
            self.unscoped_instances.extend(instance.then_some(g));
            self.table.push_aligned(
                g,
                Global {
                    name: e.name.clone(),
                    kind: e.kind,
                    site: e.site,
                    kernel: KernelRef::Unadmitted,
                    level_names: Vec::new(),
                    level_bounds: Default::default(),
                    telescope: Default::default(),
                    determined: Vec::new(),
                    module: crate::elab::ModulePrefix::default(),
                    home: Some(std::sync::Arc::from(&*self.kernel_prefix)),
                    set: Default::default(),
                    unfoldable: false,
                    private: false,
                    axiom: false,
                    pattern,
                    instance,
                    lends: Vec::new(),
                },
            );
        }
        let rows_of_the_scope_checker = scope.len();
        debug_assert_eq!(self.table.len(), rows_of_the_scope_checker);
        if let Some(tok) = group {
            if err.kind == crate::scope::ScopeErrorKind::NotChecked {
                // never checked, for an error reported elsewhere: rejected, with the reason as a
                // note and no error of its own — as a member of a refused `mutual` block is
                let mut rep =
                    figs.sibling_report(tk.text(tok).to_string(), tk.span(tok), Status::Rejected);
                rep.note(Note::new(
                    err.span,
                    NoteKind::NotChecked,
                    err.message.finding(),
                ));
                self.decls.push(rep);
            } else {
                self.reject(
                    &figs,
                    tk,
                    tok,
                    ElabError::from(err.clone()),
                    Vec::new(),
                    Vec::new(),
                );
                self.reported.insert(err.span);
            }
        }
        entered
    }

    fn admit(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        match self.begin(tk, scope, group) {
            Err(minted) => Ok(minted),
            Ok(declared) => self.admit_declared(tk, scope, group, &declared),
        }
    }

    /// A group whose names are all read off its syntax is kept: they are declared, the scope
    /// checker goes on with them, and the group is admitted at [`Admit::admit_kept`]. Not kept: a
    /// group that is not declared ahead ([`declares_ahead`]); an `open`, whose fields the scope checker waits for.
    fn announce(&mut self, tk: Toks<'_>, scope: &mut GlobalTable, group: Scoped) -> Announced {
        if !declares_ahead(tk, &group) || matches!(group.kind, ScopedKind::Open { .. }) {
            return Announced::Now(group);
        }
        match self.begin(tk, scope, &group) {
            Err(minted) => Announced::Taken(minted),
            Ok(declared) => {
                let names = declared.names();
                self.kept.push_back((group, declared));
                #[cfg(test)]
                KEPT_AT_ONCE.with_borrow_mut(|log| log.push(self.kept.len()));
                Announced::Taken(names)
            }
        }
    }

    fn refused_too(&mut self, more: Vec<(Span, ScopeError)>) {
        for all in more.chunk_by(|a, b| a.0 == b.0) {
            let its = |d: &&mut DeclReport| d.span == all[0].0 && !d.errors.is_empty();
            if let Some(d) = self.decls.iter_mut().find(its) {
                d.errors.extend(all.iter().map(|it| it.1.clone().into()));
            }
        }
    }

    fn ends(&mut self, tk: Toks<'_>, scope: &mut GlobalTable) {
        self.settle(tk, scope);
        self.table.stands_in(&std::mem::take(&mut self.next_binds));
        self.lists_all_that_was_caught();
    }

    fn blocks_pass_on(&mut self, all: Vec<(GlobalId, String)>) {
        let start = |(g, text): (GlobalId, String)| {
            let node = whole_name(&self.table, &self.globals, g)?;
            (self.table.home.a_block_keeps(&node)).then(|| antt_text::show::Start {
                node: node.into(),
                text: text.into(),
                module: false,
            })
        };
        let all = all.into_iter().filter_map(start).collect();
        self.table.home.ways = std::mem::take(&mut self.table.home.ways).and(all);
    }

    fn admit_kept(&mut self, tk: Toks<'_>, scope: &mut GlobalTable) -> Result<(), ScopeError> {
        while let Some((group, declared)) = self.kept.pop_front() {
            let names = declared.names();
            let entered = self.admit_declared(tk, scope, &group, &declared)?;
            assert_eq!(
                entered,
                names,
                "internal error: admitting the group of `{}` entered other names (left) than were declared for it beforehand (right); this is a bug in antt, not in the file being checked: please report this",
                names.first().map_or("?", |(tok, _)| tk.text(*tok))
            );
        }
        Ok(())
    }
}

impl Elaborating {
    /// The first part of a group's admission, which takes its syntax alone: the entry's checks, and
    /// the declaring of its names. `Err`: the checks refused it, and it was entered unadmitted and
    /// reported there; these are the ids for the scope checker to bind.
    fn begin(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Declared, Vec<(TokIx, GlobalId)>> {
        let rebinds = std::mem::take(&mut self.next_rebinds);
        let binds = std::mem::take(&mut self.next_binds);
        let walked = self.next_walked.take().into();
        let blocks_bind = std::mem::take(&mut self.next_blocks_bind);
        let patterns_read = std::mem::take(&mut self.next_patterns_read);
        let question_met = self.question_met.take();
        // an entry's own group is held to the entry's checks first; one that fails is entered unadmitted and
        // reported there, and nothing further runs for it. The call has returned before any
        // elaboration starts.
        if let Some(maker) = self.checks
            && let Some(minted) = entry::refused(self, tk, scope, group, maker)
        {
            return Err(minted);
        }
        // the group's names are DECLARED here, before its key is taken or anything of it is
        // elaborated or installed: they have their ids and their scope checker's entries from
        // here on, and whichever road the group takes fills their rows
        let declared = Declared {
            rebinds,
            binds,
            blocks_bind,
            patterns_read,
            question_met,
            walked,
            ..Declared::default()
        };
        if declares_ahead(tk, group) {
            let file = self.file;
            let entry_of = |tok, kind| entry_of(tk, file, tok, kind);
            declare_rows(group, scope, &mut self.table, &entry_of, &declared);
        }
        Ok(declared)
    }

    /// No group is waiting to be admitted. Asserted wherever a file has been scoped to its end: a group left behind would have no
    /// report, and the verdict is read off the reports, so its file could be accepted over text
    /// that nobody elaborated; drained later, it would be read with another file's tokens.
    pub(super) fn nothing_kept(&self) {
        assert!(
            self.kept.is_empty() && self.nothing_is_promised(),
            "internal error: {} declaration group(s) were still waiting to be elaborated when their file had been read to its end; this is a bug in antt, not in the file being checked: please report this",
            self.kept.len()
        );
    }

    /// [`Self::tactic_calls`] gains those of `group`.
    fn list_the_tactics(&mut self, tk: Toks<'_>, group: &Scoped) {
        let Some(all) = &mut self.tactic_calls else {
            return;
        };
        let from = all.len();
        for (of, tactic, in_an_abstract_body, at) in group.tactic_calls() {
            #[expect(
                clippy::disallowed_methods,
                reason = "the row that the text's name was resolved to, which the module's file is held to"
            )]
            let tactic = self.table.stable_name(&self.globals, tactic).to_string();
            let declared = of
                .declared_names()
                .first()
                .map(|it| tk.text(*it).to_string());
            let declaration = declared.unwrap_or_else(|| group_name(tk, of));
            all.push(TacticCall {
                declaration,
                tactic,
                in_an_abstract_body,
                at,
            });
        }
        // (What is read up to an `open` line comes again, right after.)
        let from = (all[..from].iter())
            .rposition(|it| {
                all[from..]
                    .iter()
                    .all(|new| new.declaration != it.declaration)
            })
            .map_or(0, |before| before + 1);
        let mut new = all.split_off(from);
        let key = |it: &TacticCall| (it.declaration.clone(), it.tactic.clone());
        new.sort_by_cached_key(|it| (key(it), it.in_an_abstract_body, it.at.start));
        new.dedup_by_key(|it| key(it));
        new.sort_by_key(|it| it.at.start);
        all.append(&mut new);
    }

    /// The operators of the blocks around `group` are printed in operator form.
    fn reads_the_operators_around(&mut self, group: &Scoped) {
        let own = |o: &crate::scope::OpenedHere| match o.head {
            crate::scope::OpenedFrom::Global(g) if o.operator && !o.by_an_open() => {
                // (a promised definition is not in view here, so its name is read off its row)
                let row = self.table.whether_it_waits_or_not(g);
                let whole = match row.site.file == self.file {
                    true => format!("{}{}", self.kernel_prefix, row.name),
                    false => whole_name(&self.table, &self.globals, g)?,
                };
                Some((whole.into(), o.fixity?.for_the_printer()))
            }
            _ => None,
        };
        let opened = [group].into_iter().chain(group.below().next());
        let mut all = Vec::from_iter(opened.flat_map(|it| &it.opened).filter_map(own));
        let home = &mut self.table.home;
        let mut names = Vec::from_iter(all.iter().map(|it| &it.0).chain(&*home.operators).cloned());
        all.extend(home.fixities.iter().cloned());
        names.sort();
        all.sort_by(|a, b| a.0.cmp(&b.0));
        (home.operators, home.fixities) = (names.into(), all.into());
    }

    /// The rest of a group's admission, its names declared ([`Elaborating::begin`]).
    fn admit_declared(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // The names that the group binds count for what is printed from here on, admitted or not. Said here and not where the names are declared:
        // groups are declared ahead, several at a time, and are admitted one by one in the order of the text, on either road, before the
        // group's key is taken and its record judged.
        if self.units.is_empty() {
            self.table.next_place(&self.globals);
        }
        names_by_the_group(&mut self.table, tk, group);
        // (A `where` function's holes are its function's goals, and a boundary in one member of a `mutual` block can show another member's hole: so the top-level group has one numbering.)
        if self.units.is_empty() {
            self.table.holes_of_the_group = group.holes(tk);
            self.list_the_tactics(tk, group);
        }
        // every definition is compiled inside some group's admission: whatever rows came in
        // since the last one (a group's, a loaded module's) are indexed before this one starts
        self.table.index_data(&self.globals);
        // Somewhere in this group a spelling that it binds means the variable. So while the group is admitted, which is while the
        // texts of its report are printed and its record is judged, the header counts as not bringing that spelling, but for
        // `OfTheHeader::InAPattern`.
        if let Some(all) = tk.tokens().in_blocks.get()
            && !self.table.home.ways.has_blocks()
        {
            self.table.has_blocks(all);
        }
        let ways = self.table.home.ways.clone();
        let bound_before = self.table.group_binds(&declared.rebinds, &declared.binds);
        if !declared.rebinds.is_empty() {
            let rebound = |first: &str| (declared.rebinds.iter()).any(|s| **s == *first);
            self.table.home.ways = ways.less(&rebound);
        }
        self.table.stands_in(&declared.binds);
        let home = &self.table.home;
        let operators = (home.operators.clone(), home.fixities.clone());
        if !declared.binds.within.is_empty() {
            self.reads_the_operators_around(group);
        }
        // (For the line that the unfolding help advises: where an `unfolding` line stands, only the parameters of the `module _` blocks
        // around the group are in scope. Behind a qualifier that one of them hides nothing can be written there. A bare name means
        // a definition there whatever is bound.)
        let all_sealed_as = self.sealed_as.clone();
        if let Some(sealed_as) =
