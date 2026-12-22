












































                    && self.taken_on_trust_with(item).is_some_and(of_another))
                    ..row.clone()
                    kernel,
                "internal error: the hash of row {} of the elaborator's table was asked for where its item is out of view; this is a bug in antt, not in the file being checked: please report this",
                .filter(|_| self.is_a_hand || self.is_a_part)
                .filter_map(definition)
                .get()
                .is_some_and(|row| row.set.if_found().is_ok_and(|it| !it.is_empty()))
                .iter()
                all.memo[at].rhash.take();
                Box::new(Global {
                false => all.promised_names.remove(name),
                g.0
                globals.items().def(d).is_some(),
                let kernel = KernelRef::Waiting(n);
                self.shown_to_the_hand.borrow_mut().1.insert(d, answer);
                self.tells(&mut self.common.shown_calls_to_write());
                true => all.promised_names.insert(Arc::clone(name), g),
                || (cut.all_that_is_loaded
                || (globals.cons_named(name).iter()).any(|c| self.had_come(ItemRef::Data(c.data))))
                || self.cut.is_none()
                || self.lookup(globals, name).is_some()
                || self.lookup_data(globals, name).is_some()
                })
            "internal error: row {} of the elaborator's table was promised twice, kept twice, or is not filled; this is a bug in antt, not in the file being checked: please report this",
            "internal error: the elaborator's table was to be written while another thread reads it; this is a bug in antt, not in the file being checked: please report this",
            && (self.is_promised_by_now(name)
            && (self.promised_names.get(name)).is_some_and(|g| self.listed_by_now(*g).is_some())
            && let KernelRef::Def(d) | KernelRef::Sealed(d) = self.kernel_of(g)
            (self.came_lately.get(&item)).is_none_or(|at| *at <= cut.stamp)
            (self.shown_to_the_hand).replace((self.how_far(globals), Default::default()));
            );
            ..Table::default()
            _ => None,
            all_that_is_loaded: false,
            answer
            assert!(
            common: Arc::clone(&self.common),
            cut: Some(cut),
            DataName::Record(record) => self.had_come(ItemRef::Record(*record)),
            DataName::Sort(sort) => self.had_come(ItemRef::Data(sort.data)),
            false => read().is_behind(globals),
            fixities: self.home.fixities.clone(),
            g.0
            group_bound: self.group_bound.clone(),
            header: self.header.clone(),
            header: self.header.clone(),
            header_rebound: self.header_rebound.clone(),
            holes: self.holes_of_the_group.clone(),
            home: self.home.clone(),
            if all.rows[at]
            if self.is_a_hand || self.is_a_part {
            if self.is_a_part {
            implicits_shown: self.implicits_shown,
            index.extend(globals, tail());
            is_a_hand: true,
            ItemRef::Def(d) => Some(*d),
            known.get(&d).filter(|_| holds).copied()
            let (upto, known) = &*self.shown_to_the_hand.borrow();
            let answer = [index.is_a_memo(d), index.is_a_step(d)];
            let at = (later.0 - all.first) as usize;
            let holds = *upto == self.how_far(globals);
            let index = self.shown_calls_now(globals);
            let mut index = self.common.shown_calls_to_write();
            loaded || came.settled.is_none_or(|(_, at)| self.sees(at)),
            match promised {
            None => row,
            None => self.0.insert(name.to_string(), now).is_none(),
            now: self.now,
            openers: self.home.openers.clone(),
            operators: self.home.operators.clone(),
            self.index_data(globals);
            self.promised_looks.borrow_mut().insert(g);
            self.sees(came.filled) || (loaded && came.loaded),
            self.tells(&mut index);
            shared: Arc::clone(&self.shared),
            Some((n, _)) => self.common.waits(n).as_it_waited.get_or_init(|| {
            Some(at) => std::mem::replace(at, now.min(*at)) > now,
            stamp: self.now,
            tail_of(globals)
            true => self.shown_to_the_hand.borrow().0 != self.how_far(globals),
            was != promised && all.rows[at].get().is_some(),
            ways: self.home.ways.clone(),
            {
            || (self.came.get(self.at(g))).is_none_or(|came| self.was_there(*came) == [true; 2]);
            }
            }
            }
            }),
            };
        &self,
        &self.shared
        (globals.lookup(name)).filter(|d| self.had_come(ItemRef::Def(*d)) && !self.is_coming(name))
        (names.0.iter()).filter_map(|(name, at)| self.sees(*at).then_some(name))
        (self.came_lately).extend(items.iter().map(|d| (ItemRef::Def(*d), now)));
        (self.cut.iter_mut()).for_each(|cut| cut.all_that_is_loaded = true);
        )
        );
        [
        ]
        all.came[at].filled = now;
        all.promised = all.promised + usize::from(promised) - usize::from(was);
        Arc::get_mut(&mut self.shared).expect(
        assert!(
        at
        drop(index);
        filled.then(|| match came.settled.filter(|_| !settled) {
        for later in all.entered.iter().rev().take_while(|it| **it != g) {
        found.filter(|found| match found {
        globals.name_taken(name)
        globals: &Globals,
        if (self.came.get(self.at(g))).is_some_and(|it| it.promised)
        if Arc::strong_count(&self.shared) == 1 {
        if is_behind {
        if let Some(name) = all.memo[at].name.get() {
        if self.promised > 0 && (self.came.get(self.at(g))).is_some_and(|it| it.promised) {
        index.installed(globals.defs().len(), tail, promised);
        known.unwrap_or_else(|| {
        let (kernel, in_a_block) = (now.kernel, !now.module.blocks.is_empty());
        let (now, at) = (self.stamp(), self.at(g));
        let [filled, settled] = self.was_there(came);
        let all = tail.iter().chain(promised).map(|d| ItemRef::Def(*d));
        let all: &mut Shared = self;
        let all: &mut Shared = self;
        let came = self.came[self.at(g)];
        let cut = self.cut.unwrap_or(Cut {
        let definition = |it: &ItemRef| match it {
        let ends = [tail_of(globals).first(), tail_of(globals).last()].map(|it| it.copied());
        let found = globals.lookup_data(name).filter(|_| !self.is_coming(name));
        let is_behind = match self.is_a_hand || self.is_a_part {
        let known = {
        let listed = self.cut.is_none()
        let loaded = self.cut.is_none_or(|cut| cut.all_that_is_loaded);
        let mut index = self.common.shown_calls_to_write();
        let now = self.stamp();
        let of_another = |module: &str| self.home.prefix.strip_suffix('.') != Some(module);
        let read = || (self.common.shown_calls.read()).unwrap_or_else(PoisonError::into_inner);
        let tail = || {
        let was = std::mem::replace(&mut all.came[at].promised, promised);
        let was = std::mem::replace(self.row_mut(g), now).kernel;
        listed.then(|| self.looks_at(g)).map(|()| g)
        match self.0.get_mut(name) {
        names.0.get(name).is_some_and(|at| self.sees(*at))
        read()
        self.came_lately = Default::default();
        self.came_whatever_the_stand(&all.collect::<Vec<_>>());
        self.common.shown_calls_to_write().sets_apart(items);
        self.cut.is_none_or(|cut| stamp <= cut.stamp)
        self.cut.is_none_or(|cut| {
        self.cut.map_or(self.now, |cut| cut.stamp)
        self.is_loading = false;
        self.is_loading = true;
        self.is_promised_by_now(name);
        self.lists_the_row_of(g, kernel, in_a_block);
        self.log.stands = false;
        self.log.stands = true;
        self.marks(g, false);
        self.marks(g, false);
        self.marks(g, true);
        self.now += 1;
        self.out_of_turn.get(&d).copied()
        self.out_of_turn.insert(d, at);
        self.promised > 0
        self.promised_looks.replace(looks.into_iter().collect());
        self.promised_looks.take().into_sorted().collect()
        self.rows[self.at(g)].get().expect("filled")
        self.stands_no_more_for(g, was);
        self.tells(&mut index);
        Some((ends, self.version()))
        Stand {
        swap(&mut self.cut, &mut at.cut);
        swap(&mut self.group_bound, &mut at.group_bound);
        swap(&mut self.header, &mut at.header);
        swap(&mut self.header_rebound, &mut at.header_rebound);
        swap(&mut self.holes_of_the_group, &mut at.holes);
        swap(&mut self.home.fixities, &mut at.fixities);
        swap(&mut self.home.openers, &mut at.openers);
        swap(&mut self.home.operators, &mut at.operators);
        swap(&mut self.home.ways, &mut at.ways);
        Table {
        use std::mem::swap;
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        })
        })
        });
        };
        };
        };
        };
    ) -> std::sync::RwLockReadGuard<'_, super::shown_calls::Index> {
    /// (Asked at each call that is read back, so a hand keeps the answers.)
    /// (The hash of a promised row is kept for all, so it is not to be made where the kernel hides the row's item.)
    /// `g`, which is listed under a kernel item, if it was so where the table stands.
    /// `Globals::lookup_data`, of what had come.
    /// `Globals::lookup`, of what had come.
    /// `Globals::name_taken`, of what had come.
    /// `items`: the kernel's, which the index of functions by cases reads when they are installed.
    /// `row`, the row of `g`, as it was where the table stands. `None`: it was not filled.
    /// A load by need begins. Where the table stands at a place, a later group may have loaded some of what is wanted: so from now on all that was loaded is in view.
    /// A table for another thread, over the same rows. Until it is dropped no table of the session can be written.
    /// Adds `name` at `now`, and says whether it was not there then.
    /// From now on the table answers as it did at `at`, and what is written counts as written there. It returns where the table stood, to go back by.
    /// it came with a load by need
    /// items of cached modules are in view whenever they were loaded ([`Table::begins_to_load`])
    /// No stand is held any more.
    /// The filled row `g` may yet change ([`Table::break_promise`]), so each look at it is noted ([`Table::promised_looks`]).
    /// The filled row `g`, for whoever keeps or breaks its promise.
    /// The index of functions by cases, brought up to date.
    /// The kernel has installed `tail`, what a hand admitted, in that order, with `promised`, what it was admitted for.
    /// The promised row `g` becomes `now`. The hashes of the sets that were filled after it are worked out anew.
    /// The promised row `g` stays as it is.
    /// The promised rows that this table has handed out, named, hashed or found since this was last asked.
    /// What is written now is stamped with this.
    /// Where the table stands now. What is written from now on is out of that stand's view.
    /// Where the term arena stood at the definition's place in its text, if it came into the kernel later.
    /// Whether `item` is none of those that the walk has brought or promised since the table's stand.
    /// Whether a promised row bears the kernel name `name`. It may yet be free, so this is a look at the row.
    /// Whether the row was filled, and whether it was settled if it waited.
    all_that_is_loaded: bool,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    crate::hash::Map<DefId, [bool; 2]>,
    cut: Option<Cut>,
    fixities: Arc<[(Arc<str>, antt_text::show::Fixity)]>,
    fn deref(&self) -> &Shared {
    fn deref_mut(&mut self) -> &mut Shared {
    fn how_far(&self, globals: &Globals) -> Option<([Option<ItemRef>; 2], usize)> {
    fn is_promised_by_now(&self, name: &str) -> bool {
    fn marks(&mut self, g: GlobalId, promised: bool) {
    fn sees(&self, stamp: u32) -> bool {
    fn was_there(&self, came: Came) -> [bool; 2] {
    globals.tail()
    group_bound: Vec<Arc<GroupBinds>>,
    header: Arc<super::Header>,
    header_rebound: Vec<String>,
    holes: super::meta::HolesOfTheText,
    openers: Arc<[String]>,
    operators: Arc<[Arc<str>]>,
    Option<([Option<ItemRef>; 2], usize)>,
    pub filled: u32,
    pub fn out_of_turn(&self, d: DefId) -> Option<u32> {
    pub loaded: bool,
    pub promised: bool,
    pub settled: Option<(u32, u32)>,
    pub(crate) fn begins_to_load(&mut self) {
    pub(crate) fn break_promise(&mut self, g: GlobalId, now: Global) {
    pub(crate) fn came_out_of_turn(&mut self, d: DefId, at: u32) {
    pub(crate) fn had_come(&self, item: ItemRef) -> bool {
    pub(crate) fn hand(&mut self, globals: &Globals) -> Table {
    pub(crate) fn has_loaded(&mut self) {
    pub(crate) fn installed(&mut self, globals: &Globals, tail: &[DefId], promised: &[DefId]) {
    pub(crate) fn keep(&mut self, g: GlobalId) {
    pub(crate) fn listed_by_now(&self, g: GlobalId) -> Option<GlobalId> {
    pub(crate) fn lookup(&self, globals: &Globals, name: &str) -> Option<DefId> {
    pub(crate) fn lookup_data(&self, globals: &Globals, name: &str) -> Option<DataName> {
    pub(crate) fn no_stand_is_held(&mut self) {
    pub(crate) fn promise(&mut self, g: GlobalId, items: &[DefId]) {
    pub(crate) fn promised_looks(&self) -> Vec<GlobalId> {
    pub(crate) fn promised_looks_are(&self, looks: Vec<GlobalId>) {
    pub(crate) fn stand(&mut self) -> Stand {
    pub(crate) fn stand_at(&mut self, mut at: Stand) -> Stand {
    pub(crate) fn whatever_the_stand(&self, g: GlobalId) -> &Global {
    pub(super) fn as_it_stood<'t>(&'t self, g: GlobalId, row: &'t Global) -> Option<&'t Global> {
    pub(super) fn gets(&mut self, name: &str, now: u32) -> bool {
    pub(super) fn has_by_now(&self, names: &Since, name: &str) -> bool {
    pub(super) fn is_a_memo_or_a_step(&self, globals: &Globals, d: DefId) -> [bool; 2] {
    pub(super) fn its_item_is_in_view(&self, globals: &Globals, g: GlobalId) {
    pub(super) fn looks_at(&self, g: GlobalId) {
    pub(super) fn names_by_now<'t>(&'t self, names: &'t Since) -> impl Iterator<Item = &'t String> {
    pub(super) fn shown_calls_now(
    pub(super) fn stamp(&self) -> u32 {
    pub(super) fn the_kernel_had(&self, globals: &Globals, name: &str) -> bool {
    reason = "the table's own code"
    stamp: u32,
    type Target = Shared;
    ways: antt_text::show::Ways,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#![allow(
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, Default)]
#[derive(Clone, Debug)]
#[derive(Debug, Default)]
);
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A [`Table`] for another thread ([`Table::hand`]), and the table as it stood at a group's place in its module ([`Stand`]).
/// Names, each with the stamp under which it first came.
/// Of a row: the stamps ([`Table::stamp`]) of its fill and, with the number under which it waited, of its settling.
/// The first and the last of a hand's own definitions when the index was brought up to date, if it was, and the answers since.
/// The last stamp that is in view.
/// What the kernel's hand has admitted and not yet published.
/// Where a table stands ([`Table::stand`]): how far it had come, and what it held of the group in hand.
fn tail_of(globals: &Globals) -> &[ItemRef] {
impl Since {
impl std::ops::Deref for Table {
impl std::ops::DerefMut for Table {
impl Table {
pub(crate) struct Since(std::collections::BTreeMap<String, u32>);
pub(crate) struct Stand {
pub(super) struct Came {
pub(super) struct Cut {
pub(super) type ShownSoFar = (
use antt_terms::globals::{DataName, ItemRef};
use antt_terms::Globals;
use antt_terms::syntax::DefId;
use crate::ast::GlobalId;
use std::sync::{Arc, PoisonError};
use super::{Global, GroupBinds, KernelRef, Shared, Table};
}
}
}
}
}
}
}
}
