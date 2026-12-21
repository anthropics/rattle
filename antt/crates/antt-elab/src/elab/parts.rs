// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table in parts, for modules that are walked side by side. A walk writes into a part of its own. When it ends, the part is set aside,
//! and every thread can read it.
//!
//! WHAT A WALK MAY GO BY. Its own part; the parts of what it imports, which were set aside before it was begun; and what a load has brought, once that load is over: whoever finds
//! something loaded asks [`Table::a_load_is_unpublished`] AFTERWARD, and waits for the loader if so. A row that the load under way has settled still waits, to a walk, and a name
//! that it brings is not found. It can see more, half written, and nothing that it says or saves may turn on that.
//! A settled definition can get its body at any moment, so it is read once for a question; the rows of what the body names are out by then.
#![allow(
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    reason = "the table's own code"
)]

use super::{Global, KernelRef, Shared, Table, Waiting, derived::SortDerived};
use crate::appended::Appended;
use crate::ast::GlobalId;
use crate::carried::shelf::Shelf;
use crate::hash::Map;
use crate::scope::GlobalTable;
use crate::sparse::{Numbers, Parts, STEP, Sparse};
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};

type Assumed = (Option<String>, String);

/// What all tables of a session share, and may write at any time.
#[derive(Default)]
pub struct Common {
    pub(crate) cores: crate::session::refining::Cores,
    pub(crate) for_the_core: crate::session::host::ForTheCore,
    /// the session's functions by cases, for what is displayed alone ([`super::seen::Seen::shown_call`])
    pub(super) shown_calls: RwLock<super::shown_calls::Index>,
    /// the whole names of the definitions that stand in with their bodies refused, for the reports and the words of refusals (`crate::session::name_the_refused`)
    refused_bodies: RwLock<crate::hash::TextSet<String>>,
    /// [`Table::table_made`]. It is asked only of an item in hand, whose module's table is made
    pub(super) fixities: RwLock<crate::hash::TextMap<String, Option<antt_text::show::Fixity>>>,
    /// [`Table::took_on_trust`], and for each kind of item the number of the load that brought it
    pub(super) on_trust: Appended<Arc<str>>,
    pub(super) load_that_brought: [Numbers; 3],
    /// [`Table::whose`]
    whose: [Numbers; 3],
    /// how many items of each kind are the build's own
    the_builds: std::sync::OnceLock<[usize; 3]>,
    /// what the rows wait for whose kernel items have not entered, each at the number that its row holds ([`KernelRef::Waiting`]). An entry stays when
    /// its row is settled ([`Table::settle`])
    pub(super) waiting: Appended<Waits>,
    /// in a check that loads cached modules by need: which of their kernel items have entered, what each is called, and what it needs
    /// (`crate::by_need`). Empty otherwise
    by_need: RwLock<crate::by_need::Entered>,
    goes_by_need: AtomicBool,
    /// whether that has been written by a load whose rows are not set aside yet
    unpublished: AtomicBool,
    /// somebody has gone by a row that had not been looked up ([`crate::scope::NotLookedUp`], [`super::Members`])
    pub(crate) row_missed: Arc<AtomicBool>,
    /// a set has come without its members ([`super::Members`])
    pub(crate) some_sets_wait: AtomicBool,
    /// the code behind the tactics' rows, each at the number that its row holds ([`KernelRef::Tactic`])
    pub(super) tactics: super::Tactics,
    /// the hashes of the kernel items of the session that the rows stand for ([`Table::hashes`])
    pub(super) digests: super::ForTheCache,
    /// for each kernel item that was asked about, one hash of all that it rests on (`crate::carried`, `rests`): made once, since an
    /// item never changes
    rests: crate::carried::Wholes,
    /// the open parts of lower steps' modules, by the ids of the rows on their shelves, and by the modules' names
    shelves: Parts<Shelf>,
    shelves_by_name: RwLock<crate::hash::TextMap<String, Arc<Shelf>>>,
    /// how many ids from [`SHELVES`] on are spent
    spent_on_shelves: AtomicU32,
    /// the shelved rows whose items have entered, in that order
    off_the_shelves: Appended<GlobalId>,
    parts: Parts<Shared>,
    /// those of them in which something is derived
    with_derived: Appended<Arc<Shared>>,
    /// the row of each definition in the parts that were set aside
    pub(super) rows_of_definitions: Numbers,
    definitions_in_blocks: Numbers,
    /// by data declaration, and by record: the parts that say something of it
    about: [Sparse<[OnceLock<Arc<Shared>>; 3]>; 2],
    assumed: Sparse<OnceLock<Box<(u32, Assumed, bool)>>>,
    all_assumed: Appended<u32>,
    axioms: AtomicUsize,
    /// the rows of the parts that were set aside, by stable name, and how many parts that covers
    names: RwLock<(Map<Arc<str>, GlobalId>, usize)>,
    /// how many loads are over. To a walk, what the load under way brings has not come ([`Table::this_load`])
    whole: AtomicUsize,
    /// how often something was loaded
    pub(super) loads: AtomicUsize,
    parts_named: AtomicUsize,
    lists_of_fills: AtomicU64,
    /// the next free id of each run of ids that nobody is writing in, and how many runs have been dealt out
    lanes: Mutex<(Vec<u32>, u32)>,
    /// how many ids from [`FOR_LOADS`] on are spent; `u32::MAX` while a load writes there
    spent_on_loads: AtomicU32,
    /// [`super::seen::Seen::natives`]
    pub(super) natives: OnceLock<super::seen::OfNatives>,
    /// one copy of each [`Global::telescope`]
    telescopes: Mutex<crate::hash::TextMap<Telescope, Telescope>>,
}

type Telescope = Arc<[Option<crate::ast::ImplicitBinder>]>;

impl std::fmt::Debug for Common {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.parts.fmt(f)
    }
}

/// The ids from here to [`LANES`] are for the rows on the shelves.
const SHELVES: u32 = 1 << 30;
/// The ids from here to [`FOR_LOADS`] are dealt out in runs of [`LANE`].
const LANES: u32 = 1 << 31;
const LANE: u32 = 1 << 23;
/// The ids from here up are not dealt out. Loads in the middle of a walk take them one after another, since one load can bring more rows than a run holds.
const FOR_LOADS: u32 = LANES + 192 * LANE;

/// The end of the ids that a part may give which begins at `first`. The step after its last lies in the same run.
pub(crate) fn end_of_ids(first: u32) -> u32 {
    match first {
        ..SHELVES => SHELVES - STEP,
        FOR_LOADS.. => u32::MAX - 2 * STEP,
        _ => first - first % LANE + LANE - STEP,
    }
}

/// The run of ids in which `g` lies (0: the session's own), and its place there: for a table by row.
pub(crate) fn run_and_place(g: GlobalId) -> (u32, u32) {
    (g.0.checked_sub(SHELVES)).map_or((0, g.0), |above| (1 + above / LANE, above % LANE))
}

/// The one of `shelves` that has the row `g`.
#[inline]
pub(crate) fn shelf_with(shelves: &Parts<Shelf>, g: GlobalId) -> Option<&Shelf> {
    (SHELVES..LANES).contains(&g.0).then_some(())?;
    shelves.with(g.0).filter(|it| it.ids().contains(&g.0))
}

/// A row on a shelf, as it waits under its own id.
pub(crate) struct Shelved {
    pub entry: crate::scope::GlobalEntry,
    pub row: Global,
    pub(super) memo: super::RowMemo,
    waits: Waits,
}

impl Shelved {
    pub(crate) fn new(
        (entry, row): (crate::scope::GlobalEntry, Global),
        waiting: Waiting,
        hash: antt_text::hash::Digest,
    ) -> Shelved {
        let memo = super::RowMemo {
            name: Arc::clone(&waiting.name).into(),
            rhash: hash.into(),
        };
        let waits = Waits::new(waiting);
        Shelved {
            entry,
            row,
            memo,
            waits,
        }
    }
}

impl Common {
    /// Puts the equal telescope that is kept in the place of `telescope`.
    pub(super) fn share(&self, telescope: &mut Telescope) {
        let mut kept = (self.telescopes.lock()).unwrap_or_else(PoisonError::into_inner);
        match kept.get(&**telescope) {
            Some(kept) => *telescope = Arc::clone(kept),
            None => _ = kept.insert(Arc::clone(telescope), Arc::clone(telescope)),
        }
    }

    #[inline]
    pub(crate) fn shelf(&self, g: GlobalId) -> Option<&Shelf> {
        shelf_with(&self.shelves, g)
    }

    /// The shelved row of that stable name.
    pub(crate) fn shelved(&self, name: &str) -> Option<GlobalId> {
        let all = (self.shelves_by_name.read()).unwrap_or_else(PoisonError::into_inner);
        let mut dots = name.rmatch_indices('.').take_while(|_| !all.is_empty());
        dots.find_map(|(dot, _)| all.get(&name[..dot])?.named(name))
    }

    pub(super) fn waits(&self, n: u32) -> &Waits {
        if let Some(shelf) = self.shelf(GlobalId(n)) {
            return &shelf.row(GlobalId(n)).waits;
        }
        self.waiting
            .get(n as usize)
            .expect("a number that was given")
    }

    pub(super) fn shown_calls_to_write(&self) -> RwLockWriteGuard<'_, super::shown_calls::Index> {
        (self.shown_calls.write()).unwrap_or_else(PoisonError::into_inner)
    }

    pub(crate) fn named(&self, name: &str) -> Option<GlobalId> {
        let names = self.names.read().unwrap_or_else(PoisonError::into_inner);
        names.0.get(name).copied()
    }

    pub(super) fn a_list_of_fills(&self) -> u64 {
        self.lists_of_fills.fetch_add(1, Ordering::Relaxed) + 1
    }

    fn a_lane(&self) -> u32 {
        let mut lanes = self.lanes.lock().unwrap_or_else(PoisonError::into_inner);
        lanes.0.pop().unwrap_or_else(|| {
            assert!(
                lanes.1 < (FOR_LOADS - LANES) / LANE,
                "more walks at once than runs of ids"
            );
            lanes.1 += 1;
            LANES + (lanes.1 - 1) * LANE
        })
    }

    fn lane_is_free(&self, next: u32) {
        let mut lanes = self.lanes.lock().unwrap_or_else(PoisonError::into_inner);
        // (one that is half full is left)
        if next % LANE < LANE / 2 {
            lanes.0.push(next);
        }
    }
}

pub(super) struct Waits {
    pub it: Waiting,
    /// its row as it waited, made for whoever stands before the row was settled ([`Table::stand_at`])
    pub as_it_waited: OnceLock<Box<Global>>,
    /// its row as it was settled, if it had been set aside, and by which load
    pub settled: OnceLock<(Box<Global>, usize)>,
}

impl Waits {
    pub(super) fn new(it: Waiting) -> Waits {
        let (as_it_waited, settled) = Default::default();
        Waits {
            it,
            as_it_waited,
            settled,
        }
    }
}

/// Rows by the numbers of definitions: four bytes each from `first` on.
#[derive(Debug, Default)]
pub(super) struct ByDefinition {
    first: u32,
    rows: Vec<u32>,
    below: Map<u32, GlobalId>,
}

impl ByDefinition {
    #[inline]
    pub(super) fn get(&self, d: u32) -> Option<GlobalId> {
        match d.checked_sub(self.first) {
            Some(at) => (self.rows.get(at as usize).copied())
                .filter(|g| *g != u32::MAX)
                .map(GlobalId),
            None => self.below.get(&d).copied(),
        }
    }

    pub(super) fn list(&mut self, d: u32, g: GlobalId) {
        let Some(at) = d.checked_sub(self.first).map(|at| at as usize) else {
            self.below.entry(d).or_insert(g);
            return;
        };
        if self.rows.len() <= at {
            self.rows.resize(at + 1, u32::MAX);
        }
        if self.rows[at] == u32::MAX {
            self.rows[at] = g.0;
        }
    }

    pub(super) fn forget(&mut self, d: u32) {
        match d.checked_sub(self.first) {
            Some(at) => self
                .rows
                .get_mut(at as usize)
                .into_iter()
                .for_each(|g| *g = u32::MAX),
            None => _ = self.below.remove(&d),
        }
    }

    fn all(self) -> impl Iterator<Item = (u32, u32)> {
        let listed = (self.first..)
            .zip(self.rows)
            .filter(|(_, g)| *g != u32::MAX);
        listed.chain(self.below.into_sorted().map(|(d, g)| (d, g.0)))
    }
}

/// The kernel items that have come through one table.
#[derive(Debug, Default)]
pub(crate) struct Log {
    /// those that have settled, in that order
    items: Vec<ItemRef>,
    /// how many of them the index of functions by cases has been told of
    told: std::cell::Cell<usize>,
    /// how many had come when a part was last set aside
    published: usize,
    /// [`Table::items_are`]
    whose: Option<u32>,
    pub(super) last_load: Option<usize>,
    /// whether a stand is held ([`Table::stand`])
    pub(super) stands: bool,
}

pub(super) fn kind_and_id(item: ItemRef) -> (usize, u32) {
    match item {
        ItemRef::Def(d) => (0, d.0),
        ItemRef::Data(x) => (1, x.0),
        ItemRef::Record(r) => (2, r.0),
    }
}

/// A table's own part, while it writes into another ([`Table::loads_apart`]).
pub(crate) struct Aside {
    shared: Arc<Shared>,
    noted: Vec<std::cell::Cell<u64>>,
    cut: Option<super::hand::Cut>,
    stands: bool,
    scope: Option<GlobalTable>,
}

impl Table {
    /// The place of `g` among the rows of this table's own part; past their end if it is none of them.
    #[inline]
    pub(super) fn at(&self, g: GlobalId) -> usize {
        g.0.wrapping_sub(self.first) as usize
    }

    /// The part that holds the row `g`, and its place there.
    #[inline]
    pub(crate) fn part(&self, g: GlobalId) -> (&Shared, usize) {
        let at = self.at(g);
        if self.is_a_part
            && at >= self.rows.len()
            && let Some(part) = self.common.parts.with(g.0)
        {
            return (part, (g.0 - part.first) as usize);
        }
        (self, at)
    }

    /// The row `g` of a part that was set aside, or on a shelf.
    pub(super) fn set_aside_as(&self, g: GlobalId) -> Option<&Global> {
        if let Some(shelf) = self.common.shelf(g) {
            let it = shelf.row(g);
            let settled = (it.waits.settled.get()).filter(|(_, load)| self.sees_the_load(*load));
            return Some(settled.map_or(&it.row, |(settled, _)| settled));
        }
        let part = self.common.parts.with(g.0)?;
        Some(self.settled_or_not(part.rows.get((g.0 - part.first) as usize)?.get()?))
    }

    /// Whether the row of `g`, which does not wait, is the same for all who look, and stays so: it was set aside, and never waited or was settled by a load
    /// that is over; or it is not promised, no later row is out of view, and whoever takes it back says so ([`crate::session::host::ForTheCore::a_row_goes`]).
    pub(crate) fn stays(&self, g: GlobalId) -> bool {
        if let Some(came) = self.came.get(self.at(g)) {
            return !came.promised && self.cut.is_none();
        }
        let whole = self.common.whole.load(Ordering::SeqCst);
        let settled = |it: &Waits| it.settled.get().is_some_and(|it| it.1 < whole);
        if let Some(shelf) = self.common.shelf(g) {
            return settled(&shelf.row(g).waits);
        }
        let part = self.common.parts.with(g.0);
        let row = part.and_then(|it| it.rows.get((g.0 - it.first) as usize)?.get());
        row.is_some_and(|it| match it.kernel {
            KernelRef::Waiting(n) => settled(self.common.waits(n)),
            _ => true,
        })
    }

    fn settled_or_not<'t>(&'t self, row: &'t Global) -> &'t Global {
        match row.kernel {
            KernelRef::Waiting(n) => (self.common.waits(n).settled.get())
                .filter(|(_, load)| self.sees_the_load(*load))
                .map_or(row, |(settled, _)| settled),
            _ => row,
        }
    }

    /// The rows of the constructors or fields of the type `of`. It relies on a declaration's rows being entered together: it reads on from the type's row while the rows are types,
    /// constructors or fields of the same file.
    pub(crate) fn members_of(&self, of: GlobalId) -> impl Iterator<Item = &Global> {
        use crate::scope::GlobalKind::{Con, Field, Record, Sort};
        let file = self.as_it_is(of).map(|row| row.site.file);
        let behind = (of.0 + 1..).map_while(|g| self.as_it_is(GlobalId(g)));
        let of_types = move |row: &&Global| {
            Some(row.site.file) == file
                && matches!(row.kind, Sort | Record | Con { .. } | Field { .. })
        };
        let its = move |row: &&Global| matches!(row.kind, Con { sort: it } | Field { record: it, .. } if it == of);
        behind.take_while(of_types).filter(its)
    }

    /// The row `g`, whatever the stand.
    pub(super) fn as_it_is(&self, g: GlobalId) -> Option<&Global> {
        match self.rows.get(self.at(g)) {
            Some(row) => row.get(),
            None => self.set_aside_as(g),
        }
    }

    pub(super) fn rows_set_aside(&self) -> impl Iterator<Item = (GlobalId, &Global)> {
        (self.common.parts.from(0))
            .flat_map(|part| (part.first..).map(GlobalId).zip(&part.rows))
            .filter_map(|(g, cell)| Some((g, self.settled_or_not(cell.get()?))))
    }

    /// The rows on the shelves, of the module `of` or of all.
    pub(super) fn rows_on_shelves(
        &self,
        of: Option<crate::scope::FileId>,
    ) -> impl Iterator<Item = (GlobalId, &Global)> {
        let shelves =
            (self.common.shelves.from(0)).filter(move |it| of.is_none_or(|of| of == it.file()));
        (shelves.flat_map(|it| it.ids().map(GlobalId)))
            .filter_map(|g| Some((g, self.set_aside_as(g)?)))
    }

    pub(super) fn rows_off_the_shelves(&self) -> impl Iterator<Item = &GlobalId> {
        self.common.off_the_shelves.iter()
    }

    /// The file that declares `g`.
    pub(crate) fn file_of(&self, g: GlobalId) -> crate::scope::FileId {
        match self.common.shelf(g) {
            Some(shelf) => shelf.file(),
            None => self.whether_it_waits_or_not(g).site.file,
        }
    }

    /// The part of the module `k` is opened.
    pub(crate) fn shelves(
        &mut self,
        (part, k): (crate::session::tree::Part, usize),
        scope: &mut GlobalTable,
    ) -> Arc<Shelf> {
        let all = &*self.common;
        let ids = |rows: u32| {
            let rows = rows.next_multiple_of(STEP);
            let first = SHELVES + all.spent_on_shelves.fetch_add(rows, Ordering::Relaxed);
            assert!(
                rows < LANES - first,
                "a fault in antt, not in your text: the parts have more names than there are ids; please report this"
            );
            first
        };
        let shelf = Arc::new(Shelf::of(part, k, ids));
        if !shelf.ids().is_empty() {
            all.shelves.add(shelf.ids(), &shelf);
            scope.shelves(&shelf);
            let by_name = all.shelves_by_name.write();
            (by_name.unwrap_or_else(PoisonError::into_inner))
                .insert(shelf.part.1.module.clone(), Arc::clone(&shelf));
        }
        shelf
    }

    /// The cluster `k` of the part has entered: its rows stand for its items from now on.
    pub(crate) fn off_the_shelf(
        &mut self,
        globals: &Globals,
        (shelf, k): (&Shelf, u32),
    ) -> Result<(), String> {
        for g in shelf.rows_of(k) {
            let it = shelf.row(g);
            shelf.damaged.get().cloned().map_or(Ok(()), Err)?;
            if shelf.is_a_definition(g) {
                let d = globals.lookup(&it.waits.it.name);
                self.settle(globals, g.0, Some(d.expect("held to its cluster")))?;
            } else {
                let module = &shelf.part.1.module;
                let row = (&it.row, &*it.entry.name);
                let kernel = crate::artifact::member_that_came(globals, self, row, module)?;
                self.lists_the_row_of(g, kernel, !it.row.module.blocks.is_empty());
                let row = Box::new(Global {
                    kernel,
                    ..it.row.clone()
                });
                assert!(it.waits.settled.set((row, self.this_load())).is_ok());
                if let crate::scope::GlobalKind::Field { record, index, .. } = it.row.kind
                    && let Some(KernelRef::Record(r)) = self.filled(record).map(|it| it.kernel)
                {
                    self.fields.insert((r, index), g);
                }
            }
            self.common.off_the_shelves.push(g);
        }
        debug_assert!(
            shelf.rows_of(k).all(|g| shelf.row(g).memo.rhash.get()
                == Some(&self.unwatched(|| crate::incr::key::rhash(self, globals, g)))),
            "the hash that a part states for a row is the hash of the row with its item"
        );
        Ok(())
    }

    /// A module whose part has a row that could not be read, and why.
    pub(crate) fn a_shelf_is_damaged(&self) -> Option<(usize, String)> {
        (self.common.shelves.from(0)).find_map(|it| Some((it.module(), it.damaged.get()?.clone())))
    }

    pub(super) fn parts(&self) -> impl Iterator<Item = &Shared> {
        self.common.parts.from(0).chain([&**self])
    }

    fn about(&self, kind: usize, id: u32) -> impl Iterator<Item = &Shared> {
        let aside = (self.is_a_part.then(|| self.common.about[kind].get(id))).flatten();
        let aside = aside.into_iter().flatten().map_while(OnceLock::get);
        std::iter::once(&**self).chain(aside.map(|part| &**part))
    }

    /// The parts that can say something of the data declaration `x`.
    pub(crate) fn about_data(&self, x: u32) -> impl Iterator<Item = &Shared> {
        self.about(0, x)
    }

    fn about_item(&self, item: (u8, u32, u32)) -> impl Iterator<Item = &Shared> {
        self.about(usize::from(item.0 == 3), item.1)
    }

    pub(super) fn in_a_block(&self, item: (u8, u32, u32)) -> Option<GlobalId> {
        match item {
            (0, d, _) => (self.in_blocks.get(&item).copied())
                .or_else(|| self.common.definitions_in_blocks.get(d).map(GlobalId)),
            _ => (self.about_item(item)).find_map(|part| part.in_blocks.get(&item).copied()),
        }
    }

    pub(super) fn row_of_another_item(&self, item: (u8, u32, u32)) -> Option<GlobalId> {
        (self.about_item(item)).find_map(|part| part.rows_of_other_items.get(&item).copied())
    }

    /// The row that stands for one of `wanted`, which are forms of one item. It is noted as a row from [`Table::get`] is.
    #[track_caller]
    pub(crate) fn row_that_is(&self, wanted: &[KernelRef]) -> Option<(GlobalId, &Global)> {
        let listed = |it: &KernelRef| match it.key()? {
            (0, d, _) => self.row_of_definition(DefId(d)),
            item => self.listed_by_now(self.row_of_another_item(item)?),
        };
        let looks = self.promised_looks();
        let is_it =
            |g: &GlobalId| (self.filled(*g)).is_some_and(|row| wanted.contains(&row.kernel));
        let found = wanted.iter().filter_map(listed).find(is_it);
        self.promised_looks_are(looks);
        found.map(|g| (g, self.whether_it_waits_or_not(g)))
    }

    /// [`Shared::fields`]
    pub(crate) fn field(&self, of: (RecordId, u32)) -> Option<&GlobalId> {
        self.about(1, of.0.0).find_map(|part| part.fields.get(&of))
    }

    /// [`Shared::derived`]
    pub(crate) fn derived_for_sort(&self, of: (u32, u32)) -> Option<&SortDerived> {
        self.about_data(of.0).find_map(|part| part.derived.get(&of))
    }

    pub(crate) fn derived_for_data(
        &self,
        x: u32,
    ) -> impl Iterator<Item = (&(u32, u32), &SortDerived)> {
        (self.about_data(x)).flat_map(move |part| part.derived.range((x, 0)..=(x, u32::MAX)))
    }

    pub(crate) fn all_derived(&self) -> impl Iterator<Item = (&(u32, u32), &SortDerived)> {
        let aside = self.common.with_derived.iter().map(|part| &**part);
        aside.chain([&**self]).flat_map(|part| &part.derived)
    }

    /// [`Shared::data_sigs`]
    pub(crate) fn data_sig(&self, x: DataId) -> Option<&antt_terms::data::DataSig> {
