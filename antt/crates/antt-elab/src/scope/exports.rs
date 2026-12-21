// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module exports, and what a file has asked of other modules' tables.

use super::*;
use crate::carried::shelf::{Shelf, Shown};
use crate::pieces::InPieces;
pub use antt_bytes::reads::{Led, Walked};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// A name that denotes a global, with its fixity if any: a ROW of a module's table ([`ModuleExports`]), or a
/// name made visible unqualified (the prelude's; what a `use` line brings; what a host lends).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub spelling: String,
    pub global: GlobalId,
    pub fixity: Option<Fixity>,
    /// as a row: it is marked `pub`. (Whoever holds the row may name it; only a `pub` row may be passed on by
    /// `pub use`.) Elsewhere it says nothing
    pub public: bool,
    /// as a row: whoever holds it may unfold what it denotes, if that is a definition.
    /// Elsewhere it says nothing
    pub unfold: bool,
    /// what the name passes to the global: as a row, over the parameters of the module's `module` line ([`ModuleExports::passes`])
    pub passes: Passes,
    /// The table's module declares the global. Set by [`ModuleExports::at`] alone.
    pub own: bool,
}

impl Import {
    /// A name that is LENT into a scope and is no row of any table (the prelude's, a host's, a test's): nobody reads
    /// its marks. A row of a table is written out field by field, so that its marks are said.
    pub fn lent(spelling: &crate::names::Name, global: GlobalId, fixity: Option<Fixity>) -> Import {
        Import::lent_as(spelling.canonical().to_string(), global, fixity)
    }

    /// [`Import::lent`] under a name that antt itself holds, in its canonical spelling.
    pub(crate) fn lent_as(spelling: String, global: GlobalId, fixity: Option<Fixity>) -> Import {
        Import {
            spelling,
            global,
            fixity,
            public: true,
            unfold: true,
            passes: Passes::default(),
            own: false,
        }
    }
}

/// The name of the definition that antt makes for a `module` line with terms: a function of the line's parameters, to which a `use` line's arguments are given.
pub(crate) const PARAMETERS: &str = "module.@generated";

/// Whether antt made the name of the row, which no text writes: [`PARAMETERS`], or the definition that lists the arguments of a `pub use` line.
pub(crate) fn is_made(row: &Import) -> bool {
    row.spelling.contains('@')
}

/// A row of a module's table that denotes a MODULE: `use a.b` makes the row `b`.
#[derive(Clone)]
pub struct ModuleRow {
    pub spelling: Unmarked<'static>,
    /// that module's table as any module sees it ([`ModuleExports::outside`])
    pub table: Arc<ModuleExports>,
    pub public: bool,
}

/// (the module's name alone: its table shown whole would show the tables that it holds, and so on down)
impl std::fmt::Debug for ModuleRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ModuleRow")
            .field("spelling", &self.spelling)
            .field("table", &self.table.module)
            .field("public", &self.public)
            .finish()
    }
}

/// The rows of a module's table that denote modules ([`ModuleExports::modules`]).
#[derive(Clone, Debug, Default)]
pub struct ModuleRows(
    Vec<ModuleRow>,
    /// their places, in the order of the spellings
    Vec<u32>,
    /// the place of the first that leads to a table which lacks rows ([`LeftOut::lacks_rows`]), at once or through further rows
    Option<u32>,
    /// [`ModuleExports::with_blocks`]
    Arc<[Block]>,
);

/// The table of a named block, from outside and whole; and whether `pub` rows lead to it from the top of its file.
type Block = ([Arc<ModuleExports>; 2], bool);

impl ModuleRows {
    pub fn new(rows: Vec<ModuleRow>) -> ModuleRows {
        let mut by_spelling: Vec<u32> = (0..rows.len() as u32).collect();
        by_spelling.sort_by_key(|&at| rows[at as usize].spelling.characters());
        #[expect(
            clippy::disallowed_fields,
            reason = "only Asked::may_miss goes by this mark, and it writes down the table to which the mark leads"
        )]
        let lacks =
            |row: &ModuleRow| row.table.hidden.lacks_rows() || row.table.modules.2.is_some();
        let to_a_lack = rows.iter().position(lacks).map(|at| at as u32);
        ModuleRows(rows, by_spelling, to_a_lack, Arc::default())
    }

    /// The first row whose spelling has these characters.
    pub(crate) fn spelled(&self, characters: &str) -> Option<&ModuleRow> {
        let row = |at: &u32| &self.0[*at as usize];
        let first = (self.1).partition_point(|at| row(at).spelling.characters() < characters);
        (self.1.get(first).map(row)).filter(|row| row.spelling.characters() == characters)
    }
}

impl<'r> IntoIterator for &'r ModuleRows {
    type Item = &'r ModuleRow;
    type IntoIter = std::slice::Iter<'r, ModuleRow>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl std::ops::Deref for ModuleRows {
    type Target = [ModuleRow];
    fn deref(&self) -> &[ModuleRow] {
        &self.0
    }
}

/// Freed by a loop: a row holds the table of the module that it denotes, which holds rows of its own, as deep as
/// modules pass one another on by `pub use`.
impl Drop for ModuleRows {
    fn drop(&mut self) {
        free_tables(
            std::mem::take(&mut self.0)
                .into_iter()
                .map(|row| row.table)
                .collect(),
        );
    }
}

/// Frees `held` and the tables that they alone hold, by their rows, their [`Reach`] and their kept views, with no recursion.
#[expect(
    clippy::disallowed_fields,
    reason = "it frees tables: nothing is learned of them"
)]
fn free_tables(mut held: Vec<Arc<ModuleExports>>) {
    while let Some(table) = held.pop() {
        if let Some(mut last_use) = Arc::into_inner(table) {
            held.extend(
                std::mem::take(&mut last_use.modules.0)
                    .into_iter()
                    .map(|row| row.table),
            );
            held.extend(last_use.reach.take());
            held.extend(last_use.names.1.take_the_views());
        }
    }
}

/// A module's TABLE as some other module sees it (docs/packaging.md §1): the top-level names that the module
/// declared or brought in by `use`, constructors sharing a spelling as separate entries, each with its fixity
/// and its marks. There are two views. The module itself and the modules below it see every row; that is what
/// the session builds from [`Scoper::exports`] once the module is elaborated. Every other module sees the
/// `pub` rows ([`ModuleExports::outside`]). The loader hands a file the view that it may have
/// ([`ModuleExports::seen_whole_from`]), so whoever holds a row may name it.
///
/// Whoever reads ANOTHER module's table for a scope check asks it through [`Asked`], which writes each question down. The fields that say
/// something of the module, and the functions that read them, are on the lists of `crates/antt-elab/clippy.toml`.
#[allow(
    clippy::disallowed_fields,
    reason = "the type's own declaration: what is derived for it reads its fields. (An `expect` is not handed on to what is derived)"
)]
#[derive(Clone, Debug)]
pub struct ModuleExports {
    /// its dotted name, for messages
    pub module: String,
    /// which of the two views this is: every row, or the `pub` rows ([`ModuleExports::outside`])
    pub whole: bool,
    /// the file it was read as (go-to-definition on a `use` lands at its start)
    pub file: FileId,
    pub names: Exports,
    /// the rows that denote modules
    pub modules: ModuleRows,
    /// what this view leaves out: a use of such a spelling is told that it is private
    pub hidden: LeftOut,
    /// in the whole table: the globals that the module declares and that only it and the modules below it may name on an
    /// `unfolding` line: all but the definitions that it marks `unfoldable` and those that unfold everywhere
    /// ([`Sealing::everywhere`]), which are idle on a line. Their rows say `unfold`, which holds for the module itself
    /// and those below it; [`ModuleExports::outside`] takes it back
    pub sealed: Set<GlobalId>,
    /// which of `names`' globals have members written after a dot ([`GlobalTable::namespaces`]), but for those on a shelf: ask [`ModuleExports::is_namespace`]
    pub namespaces: Set<GlobalId>,
    /// the spellings of the rows that are spelled like a child which a `mod` line declares, in order. Before a dot such a name means the child
    pub beside_a_child: Vec<String>,
    /// its SYNTAX exports, a kind of their own: no global stands behind one, so it is no term, and
    /// it can be imported and used and nothing else (`crate::plugin`). Only a plug-in's module has any
    pub syntax: Vec<String>,
    /// a plug-in's module's identity (`crate::plugin::PluginModule::identity`), else empty
    pub identity: String,
    /// a plug-in's module's own imports, by the names its text writes, with their export sets: what
    /// its plug-in may name wherever the module's syntax is used. Else empty
    pub reach: Reach,
    /// how many level parameters its `module` line has; a host makes that line by [`crate::build::Builder::module_line`]
    pub takes: u32,
    /// what a `use` line has given to the module ([`ModuleExports::at`]). In another module's row it is over that module's parameters
    pub taken_at: Passes,
    /// Of a named block's table (`mod X where`), whose `module` is `lib.File.X`: the bytes of `lib.File`, the module whose text has the block. Else 0
    pub block_in: usize,
}

/// The spellings that a view of a table leaves out, in order, and which rows it lacks if it is a part's. Code outside antt cannot read them, and the scope check asks of one at a time, through [`Asked`], which records it. So a file that is held to all that a view says is not held to
/// this list, and a private name may come and go without moving the files of those who cannot see it.
#[derive(Clone, Default)]
pub struct LeftOut(Vec<String>, NotCarried);

/// Which rows a part lacks ([`crate::carried`]). That such a table has no row of a spelling says nothing of its module.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum NotCarried {
    /// it is no part's, or the view from outside of a part that shows its `pub` rows
    #[default]
    Nothing,
    ThePrivate,
    All,
}

impl LeftOut {
    pub(crate) fn new(mut spellings: Vec<String>) -> LeftOut {
        spellings.sort();
        spellings.dedup();
        LeftOut(spellings, NotCarried::Nothing)
    }

    pub(crate) fn of_a_part(rows: NotCarried) -> LeftOut {
        LeftOut(Vec::new(), rows)
    }

    /// Whether the view lacks rows that the same view of the whole module may have.
    pub(crate) fn lacks_rows(&self) -> bool {
        self.1 != NotCarried::Nothing
    }

    pub(crate) fn has(&self, spelling: &str) -> bool {
        (self.0.binary_search_by(|h| h.as_str().cmp(spelling))).is_ok()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(String::as_str)
    }
}

/// (It shows no spelling, or whoever holds the table could read them so.)
impl std::fmt::Debug for LeftOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("LeftOut")
    }
}

/// A module's exports in the order of their spellings; those of one spelling (constructors that share
/// it) stay in the order in which they were given. An empty one and a copy apart, only
/// [`Exports::new`] makes one, and only [`Exports::insert`] changes one, so it is always in that order,
/// and an export is found by a search. It is read as a slice.
#[derive(Clone, Debug, Default)]
pub struct Exports(Vec<Import>, OnceAsked, Option<OnAShelf>, Option<Late>);

/// Rows of a cached module's table that pass on items of modules which had not been opened when it was. The checking loop looks a row up when a text may ask for it
/// (`crate::session`, `looks_up`). None is a constructor's, or is spelled as an operator, as a name that antt made, or like another row of its table.
#[derive(Debug)]
pub(crate) struct NotLookedUp {
    /// in the order of the spellings
    rows: Vec<Unseen>,
    left: AtomicUsize,
    /// The session's. Somebody went by a row that was not looked up, so the check is to start over.
    missed: Arc<AtomicBool>,
}

#[derive(Debug)]
pub(crate) struct Unseen {
    /// the stable name of the row that it denotes, how many bytes of that are its module's name, and that module's file
    pub of: (String, usize, FileId),
    /// [`antt_formats::rows::Use::home`]
    pub home: usize,
    /// the row, with no global yet
    pub row: Import,
    /// the row with its global, and whether that has members
    pub found: std::sync::OnceLock<(Import, bool)>,
}

/// What a spelling on an `unfolding` line would mean: a row, or the whole name of one that has not been looked up.
pub type OnALine = Result<GlobalId, String>;

/// Rows to look up: one, or all.
pub(crate) type Missed = (Arc<NotLookedUp>, Option<usize>);

impl NotLookedUp {
    /// Those of the rows `which` that are left, each with its place.
    pub(crate) fn left(&self, which: Option<usize>) -> impl Iterator<Item = (usize, &Unseen)> {
        let places = which.map_or(0..self.rows.len(), |at| at..at + 1);
        (places.map(|at| (at, &self.rows[at]))).filter(|it| it.1.found.get().is_none())
    }

    pub(crate) fn is_found(&self, at: usize, global: GlobalId, has_members: bool) {
        let it = &self.rows[at];
        let row = Import {
            global,
            ..it.row.clone()
        };
        if it.found.set((row, has_members)).is_ok() {
            self.left.fetch_sub(1, Ordering::Release);
        }
    }
}

/// The rows to look up later, as one view of the table has them.
#[derive(Clone, Debug)]
struct Late {
    rows: Arc<NotLookedUp>,
    pub_alone: bool,
    /// these with the others, once all are found and somebody has gone through them
    all: Arc<std::sync::OnceLock<Vec<Import>>>,
}

impl Late {
    fn seen(&self) -> impl Iterator<Item = &Unseen> {
        (self.rows.rows.iter()).filter(|it| it.row.public || !self.pub_alone)
    }

    fn spelled(&self, spelling: &str) -> Option<(usize, &Unseen)> {
        let all = &self.rows.rows;
        let at = (all.binary_search_by(|it| (*it.row.spelling).cmp(spelling))).ok()?;
        (all[at].row.public || !self.pub_alone).then(|| (at, &all[at]))
    }
}

/// More exports, which are read when they are asked for. Each is of an item that the module declares, is `pub`, passes nothing, and is spelled as no other.
#[derive(Clone, Debug)]
struct OnAShelf {
    shown: Arc<Shown>,
    /// [`Import::own`]
    own: bool,
    /// these with the others, once somebody has gone through them
    all: Arc<std::sync::OnceLock<Vec<Import>>>,
}

impl PartialEq for Exports {
    fn eq(&self, other: &Exports) -> bool {
        **self == **other
    }
}

impl Eq for Exports {}

/// What is made of a table when it is first asked for. A copy begins without it, since its rows or its file may change, and no comparison looks at it.
#[derive(Default)]
struct OnceAsked {
    /// [`ModuleExports::other_files`]
    other_files: std::sync::OnceLock<Box<[FileId]>>,
    /// [`ModuleExports::declared_apart`]
    apart: [std::sync::OnceLock<ToldApart>; 3],
    /// [`ModuleExports::kept_at`]
    views: std::sync::Mutex<Vec<Arc<ModuleExports>>>,
    /// [`ModuleExports::passed_on_once`]
    passed_on: std::sync::OnceLock<PassedOnOnce>,
}

type ToldApart = (Vec<Arc<Declared>>, Vec<Import>);
type PassedOnOnce = (crate::elab::PassedOn, Vec<FileId>, Vec<Import>);

/// Rows of a table that need no listing: of definitions, data types and records that `module` declares under these names. (`module` and the levels are
/// empty where the kernel was not asked.)
#[derive(Debug)]
struct Declared {
    module: Arc<str>,
    passes: Passes,
    /// sorted by name, each with the number of levels of the `module` line above it
    all: Vec<(Box<str>, GlobalId, u32)>,
}

impl antt_text::show::Many for Declared {
    fn places(&self) -> usize {
        self.all.len()
    }

    fn place(&self, name: &str) -> Option<usize> {
        self.all.binary_search_by(|it| (*it.0).cmp(name)).ok()
    }

    fn name(&self, place: usize) -> Option<&str> {
        Some(&self.all[place].0)
    }

    fn number(&self, place: usize) -> u32 {
        self.all[place].1.0
    }

    fn takes(&self, place: usize, passes: &Passes) -> bool {
        let levels = self.all[place].2 as usize;
        !passes.all_given() || levels > 0 && levels == passes.levels().len()
    }
}

/// What the kernel holds for a row.
pub struct HeldAs {
    pub whole_name: String,
    /// how many levels the `module` line above it has
    pub levels: u32,
    pub sealed: bool,
}

pub(crate) type AsksTheKernel<'u> = &'u dyn Fn(GlobalId) -> Option<HeldAs>;

/// Names behind a qualifier that [`written_behind`] does not give one by one.
#[derive(Default)]
pub(crate) struct Unlisted<'u> {
    pub all: Vec<antt_text::show::Behind>,
    pub declared: Option<Apart<'u>>,
}

/// How rows that have their items' own names are told apart from the others, to stay unlisted. Those of the file `here`'s own table are left out.
#[derive(Clone, Copy)]
pub(crate) struct Apart<'u> {
    pub here: FileId,
    pub said: Said<'u>,
    /// `None`: nothing is going to be printed
    pub held: Option<AsksTheKernel<'u>>,
    /// whether a table that has a shelf is told apart too
    pub beside_a_shelf: bool,
    /// the tables whose rows are listed all the same
    pub but: &'u dyn Fn(&ModuleExports) -> bool,
    /// so is a table with an unlisted item of such a module
    pub but_of: &'u dyn Fn(&str) -> bool,
}

#[cfg(test)]
thread_local! {
    /// (test hook) How many rows of tables were gone through or copied.
    pub(crate) static ROWS_WALKED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl OnceAsked {
    fn take_the_views(&mut self) -> Vec<Arc<ModuleExports>> {
        std::mem::take((self.views.get_mut()).unwrap_or_else(std::sync::PoisonError::into_inner))
    }
}

impl Drop for OnceAsked {
    fn drop(&mut self) {
        free_tables(self.take_the_views());
    }
}

impl std::fmt::Debug for OnceAsked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("OnceAsked")
    }
}

impl Clone for OnceAsked {
    fn clone(&self) -> OnceAsked {
        OnceAsked::default()
    }
}

impl Exports {
    /// `names`, put in order.
    pub fn new(mut names: Vec<Import>) -> Exports {
        names.sort_by(|a, b| a.spelling.cmp(&b.spelling));
        Exports(names, OnceAsked::default(), None, None)
    }

    pub(crate) fn and_later(&mut self, mut rows: Vec<Unseen>, missed: &Arc<AtomicBool>) {
        rows.sort_by(|a, b| a.row.spelling.cmp(&b.row.spelling));
        let (left, missed) = (rows.len().into(), Arc::clone(missed));
        self.3 = Some(Late {
            rows: Arc::new(NotLookedUp { rows, left, missed }),
            pub_alone: false,
            all: Default::default(),
        });
    }

    /// The rows that are still to be looked up, if the row `spelling` is one of them; or, with no spelling, if there are any.
    pub(crate) fn waits(&self, spelling: Option<&str>) -> Option<Missed> {
        let late = (self.3.as_ref()).filter(|it| it.rows.left.load(Ordering::Acquire) > 0)?;
        let at = match spelling {
            Some(it) => Some(late.spelled(it).filter(|it| it.1.found.get().is_none())?.0),
            None => None,
        };
        Some((Arc::clone(&late.rows), at))
    }

    /// The rows that were to be looked up later, whether they have been or not.
    pub(crate) fn late(&self) -> impl Iterator<Item = &Unseen> {
        self.3.iter().flat_map(Late::seen)
    }

    /// The one of [`Exports::late`] that is so spelled.
    pub(crate) fn late_row(&self, spelling: &str) -> Option<&Unseen> {
        Some(self.3.as_ref()?.spelled(spelling)?.1)
    }

    /// All rows but those that have not been looked up, in order. Among them are all constructors.
    pub(crate) fn at_hand(&self) -> Vec<&Import> {
        match self.3 {
            Some(_) => self.with_those_found(),
            None => self.iter().collect(),
        }
    }

    fn with_those_found(&self) -> Vec<&Import> {
        let found = self.late().filter_map(|it| Some(&it.found.get()?.0));
        let mut all = Vec::from_iter(self.0.iter().chain(found));
        all.sort_by_key(|it| &it.spelling);
        all
    }

    /// The spellings of all rows, in order.
    pub(crate) fn spellings(&self) -> Vec<&str> {
        if self.3.is_none() {
            return self.iter().map(|it| &*it.spelling).collect();
        }
        let rows = self.0.iter().chain(self.late().map(|it| &it.row));
        let mut all = Vec::from_iter(rows.map(|it| &*it.spelling));
        all.sort_unstable();
        all
    }

    pub(crate) fn and_those(&mut self, shown: Shown) {
        let (shown, (own, all)) = (Arc::new(shown), Default::default());
        (self.1, self.2) = (OnceAsked::default(), Some(OnAShelf { shown, own, all }));
    }

    /// Among them are all operators, all names that antt made, and all that denote an item of another module but for [`Exports::late`].
    pub(crate) fn not_on_a_shelf(&self) -> &[Import] {
        &self.0
    }

    pub(crate) fn shelf(&self) -> Option<&Arc<Shelf>> {
        self.2.as_ref().map(|it| &it.shown.0)
    }

    /// Those on the shelf that denote a sealed definition; with `unfold`, only those that may unfold it.
    pub(crate) fn sealed_on_the_shelf(&self, unfold: bool) -> impl Iterator<Item = &Import> {
        (self.2.iter()).flat_map(move |it| it.shown.all(it.own, (true, unfold)))
    }

    pub fn len(&self) -> usize {
        self.0.len() + self.2.as_ref().map_or(0, |it| it.shown.len()) + self.late().count()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
            && self.late().next().is_none()
            && (self.2.iter()).all(|it| it.shown.all(false, (false, false)).next().is_none())
    }

    /// Put one more export in: after those of its spelling that are there.
    pub fn insert(&mut self, i: Import) {
        let at = self.0.partition_point(|o| o.spelling <= i.spelling);
        self.0.insert(at, i);
        self.1 = OnceAsked::default();
        self.2.iter_mut().for_each(|it| it.all = Default::default());
        self.3.iter_mut().for_each(|it| it.all = Default::default());
    }

    /// Every export of that spelling: several when constructors share it.
    pub fn named(&self, spelling: &str) -> &[Import] {
        let from = self.0.partition_point(|i| i.spelling.as_str() < spelling);
        let rest = &self.0[from..];
        let found = &rest[..rest.partition_point(|i| i.spelling == spelling)];
        if let Some(late) = self.3.as_ref().filter(|_| found.is_empty())
            && let Some((_, it)) = late.spelled(spelling)
        {
            let row = it.found.get().map(|it| std::slice::from_ref(&it.0));
            late.rows.missed.fetch_or(row.is_none(), Ordering::Relaxed);
            return row.unwrap_or_default();
        }
        let shelf = self.2.as_ref().filter(|_| found.is_empty());
        let shelved = shelf.and_then(|it| it.shown.spelled(spelling, it.own));
        shelved.map_or(found, std::slice::from_ref)
    }
}

impl std::ops::Deref for Exports {
    type Target = [Import];
    fn deref(&self) -> &[Import] {
        if let Some(late) = &self.3 {
            if self.waits(None).is_some() {
                late.rows.missed.store(true, Ordering::Relaxed);
                return &self.0;
            }
            return (late.all)
                .get_or_init(|| self.with_those_found().into_iter().cloned().collect());
        }
        let Some(it) = &self.2 else { return &self.0 };
        it.all.get_or_init(|| {
            let shelved = it.shown.all(it.own, (false, false));
            Exports::new(self.0.iter().chain(shelved).cloned().collect()).0
        })
    }
}

impl<'a> IntoIterator for &'a Exports {
    type Item = &'a Import;
    type IntoIter = std::slice::Iter<'a, Import>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A path that a text can write, and what the row that it comes to says ([`written_behind`]).
pub(crate) struct Reached {
    pub path: String,
    pub item: GlobalId,
    pub fixity: Option<Fixity>,
    /// [`Import::unfold`]
    pub unfold: bool,
    /// [`ModuleExports::passes`]
    pub passes: Passes,
}

/// What a text can write behind `q`, a name that it has for the module whose table is `table`: `q.x` for
/// each row `x` of the table, an item of that module or one that it passes on; and the same behind each module that the table has a row for,
/// `q.AA.x`, and so on down. A row that denotes several things (constructors that share a spelling) is left out; with `several` only such rows are given, once for each thing.
///
/// `asked` is told of each table whose rows are gone through, with the item beside its name (see below). `below` gives the table that a row which denotes a module leads to, in the view that
/// the caller goes by; `None`: no path goes down there. Only the rows of the items that `wanted` says yes to are given.
///
/// A name for a module may also mean an item that has members, and behind it the item's members come first. `beside`: such an item
/// for `q` itself, if there is one; further down the tables say it. `covers`: whether that item has a member spelled like the row, which is another thing
/// than what the row denotes. Such a row is left out: `q.x` would be read as the member.
///
/// With `unlisted`, a table's rows on a shelf are not given one by one: one entry of `unlisted` stands for them all, where it can; and so with the rows that [`Apart`] tells. For a text's header, those that may unfold a sealed definition are given all the same.
///
/// It goes level by level, and takes for each module the best way of the fewest names: all the ways behind one name begin alike, so a nearer name
/// hides them together, and no second one could ever be taken.
#[expect(
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    reason = "whoever calls is told of each table by `asked`, and answers for what is written down"
)]
pub(crate) fn written_behind(
    (q, beside): (&str, Option<GlobalId>),
    (table, several): (&Arc<ModuleExports>, bool),
    asked: &dyn Fn(&ModuleExports, Option<GlobalId>),
    below: &dyn Fn(&ModuleExports, &ModuleRow) -> Option<Arc<ModuleExports>>,
    wanted: &dyn Fn(GlobalId) -> bool,
    covers: &dyn Fn(GlobalId, &Import) -> bool,
    mut unlisted: Option<&mut Unlisted<'_>>,
) -> Vec<Reached> {
    let mut names = Vec::new();
    let mut met: TextSet<String> = std::iter::once(table.module.clone()).collect();
    let mut level = vec![(q.to_string(), beside, Arc::clone(table))];
    while !level.is_empty() {
        // (by module: one way to each, or modules that pass one another on crosswise would double the ways at every level)
        type Way = (String, Option<GlobalId>, Arc<ModuleExports>);
        let mut next: std::collections::BTreeMap<String, Way> = Default::default();
        for (path, beside, table) in level {
            asked(&table, beside);
            // (the asker has been told, and what it makes of this counts for nothing)
            let waits = table.names.waits(None).is_some();
            let at_once = (unlisted.as_mut()).filter(|_| !(several || beside.is_some()));
            let shelf = table.behind(&path).filter(|_| !table.whole);
            let apart = (at_once.as_ref().and_then(|it| it.declared))
                .filter(|_| !waits)
                .filter(|it| table.names.shelf().is_none() || it.beside_a_shelf && shelf.is_some())
                .filter(|it| !(it.but)(&table))
                .map(|it| (it, table.declared_apart(&it)))
                .filter(|(it, (all, _))| !all.iter().any(|of| (it.but_of)(&of.module)));
            let (at_once, apart) = match (at_once, apart) {
                (Some(unlisted), Some((it, (declared, rest)))) => {
                    unlisted.all.extend(shelf.clone());
                    let (text, others): (Arc<str>, _) =
                        (path.as_str().into(), table.file != it.here);
                    let declared = declared.iter().filter(|_| others);
                    (unlisted.all).extend(declared.map(|it| antt_text::show::Behind {
                        text: Arc::clone(&text),
                        module: Arc::clone(&it.module),
                        passes: it.passes.clone(),
                        items: Arc::clone(it) as _,
                    }));
                    (None, Some(&rest[..]))
                }
                (at_once, _) => (at_once, None),
            };
            let shelved = at_once.zip(shelf).map(|(unlisted, it)| {
                unlisted.all.push(it);
                let unfold = table.names.sealed_on_the_shelf(true);
                Exports::new(table.names.0.iter().chain(unfold).cloned().collect())
            });
            let rows = match waits {
                true => &[],
                false => apart.unwrap_or_else(|| shelved.as_ref().unwrap_or(&table.names)),
            };
            #[cfg(test)]
            ROWS_WALKED.set(ROWS_WALKED.get() + rows.len());
            let rows = rows.chunk_by(|a, b| a.spelling == b.spelling);
            for row in rows.filter(|row| (row.len() > 1) == several).flatten() {
                if !is_made(row)
                    && wanted(row.global)
                    && !beside.is_some_and(|item| covers(item, row))
                {
                    names.push(Reached {
                        path: format!("{path}.{}", row.spelling),
                        item: row.global,
                        fixity: row.fixity,
                        unfold: row.unfold,
                        passes: table.passes(row),
                    });
                }
            }
            for row in (table.modules.iter()).filter(|row| !met.contains(&row.table.module)) {
                let Some(led_to) = below(&table, row) else {
                    continue;
                };
                let beside = table.item_beside(row);
                let path = format!("{path}.{}", row.spelling);
                let length = |path: &str| (path.chars().count(), path.to_string());
                match next.get_mut(&led_to.module) {
                    Some((best, ..)) if length(best) <= length(&path) => {}
                    Some(best) => *best = (path, beside, led_to),
                    None => _ = next.insert(led_to.module.clone(), (path, beside, led_to)),
                }
            }
        }
        met.extend(next.keys().cloned());
        level = next.into_values().collect();
    }
    names
}

/// Export sets by the names that a plug-in's module's text imports them under
/// ([`ModuleExports::reach`]).
#[derive(Clone, Default)]
pub struct Reach(Arc<InPieces<(Link, ReachedSet), A_PIECE>>);

/// So that a piece with its `Arc`'s counts fits a block of 512 bytes, a size that the allocator has.
const A_PIECE: usize = 20;

/// What the lists of [`Reach::with_sets_to_come`] share.
pub(crate) type ReachPieces = crate::pieces::Pieces<(Link, ReachedSet), A_PIECE>;

#[derive(Clone)]
pub(crate) enum ReachedSet {
    Held(Arc<ModuleExports>),
    /// of a module that had not been opened when the table was made (`crate::by_need::Late`)
    ToCome(Arc<SetToCome>),
}

/// The set comes when its module is opened, which is before anyone can go through the table to it.
pub(crate) struct SetToCome {
    pub module: String,
    pub file: FileId,
    pub set: std::sync::OnceLock<Arc<ModuleExports>>,
}

impl ReachedSet {
    fn set(&self) -> &Arc<ModuleExports> {
        match self {
            ReachedSet::Held(set) => set,
            ReachedSet::ToCome(late) => (late.set.get()).expect("what an import reaches is opened"),
        }
    }
}

impl Reach {
    pub fn new(reach: Vec<(String, Arc<ModuleExports>)>) -> Reach {
        let held = |(written, set)| (Link::new(written, None), ReachedSet::Held(set));
        Reach(Arc::new(Vec::from_iter(reach.into_iter().map(held)).into()))
    }

    pub(crate) fn with_sets_to_come(
        reach: Vec<(Link, ReachedSet)>,
        pieces: &mut ReachPieces,
    ) -> Reach {
        let mark = |(link, set): &(Link, ReachedSet)| match set {
            ReachedSet::Held(set) => (link.address(), Arc::as_ptr(set) as usize),
            ReachedSet::ToCome(late) => (link.address(), Arc::as_ptr(late) as usize),
        };
        Reach(Arc::new(pieces.cut(reach, mark)))
    }

    /// (Not public: a plug-in sees the sets that its module's text imports and no further, which is
    /// as far as a reader's cached file holds them: `crate::artifact::led_into`.)
    pub(crate) fn get(&self, written: &str) -> Option<&Arc<ModuleExports>> {
        (self.0.iter().find(|(w, _)| w.module() == written)).map(|(_, e)| e.set())
    }

    pub(crate) fn sets(&self) -> impl Iterator<Item = &Arc<ModuleExports>> {
        self.0.iter().map(|(_, e)| e.set())
    }

    /// Of each set: the name under which it is imported, its module, and that module's file.
    pub(crate) fn names(&self) -> impl Iterator<Item = (&str, &str, FileId)> {
        self.0.iter().map(|(written, set)| match set {
            ReachedSet::Held(set) => (&**written.module(), &*set.module, set.file),
            ReachedSet::ToCome(late) => (&**written.module(), &*late.module, late.file),
        })
    }

    /// Takes out the sets that this alone keeps, for [`free_tables`]: none while the table's other view shares the list.
    fn take(&mut self) -> impl Iterator<Item = Arc<ModuleExports>> + use<> {
        let alone = Arc::get_mut(&mut self.0).map(std::mem::take);
        (alone.into_iter().flat_map(InPieces::into_its_own)).filter_map(|(_, set)| match set {
            ReachedSet::Held(set) => Some(set),
            ReachedSet::ToCome(late) => Arc::into_inner(late)?.set.into_inner(),
        })
    }
}

/// (the names alone: a set shown whole would show those it holds, and so on down)
impl std::fmt::Debug for Reach {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let shown = self.names().map(|(written, module, _)| (written, module));
        f.debug_map().entries(shown).finish()
    }
}

/// Freed by a loop: a set holds those of its module's imports, as deep as a plug-in's modules
/// import one another.
impl Drop for Reach {
    fn drop(&mut self) {
        free_tables(self.take().collect());
    }
}

#[expect(clippy::disallowed_fields, reason = "the table's own code")]
impl ModuleExports {
    /// The module whose text declares this table: itself, or that of a named block.
    pub fn home(&self) -> &str {
        match self.block_in {
            0 => &self.module,
            bytes => &self.module[..bytes],
        }
    }

    /// Of a named block's table: its path in [`Self::home`].
    pub(crate) fn block_path(&self) -> Option<&str> {
        (self.block_in > 0).then(|| &self.module[self.block_in + 1..])
    }

    /// A file's table with those of all its named blocks, each from outside and whole, and after those to which it has rows.
    pub(crate) fn with_blocks(mut self, all: Vec<[Arc<ModuleExports>; 2]>) -> ModuleExports {
        let public = |it: &Self| it.names.0.iter().all(|it| it.public);
        assert!(all.iter().all(|it| public(&it[1])), "`pub` rows alone");
        let (mut seen, mut todo) = (TextSet::default(), vec![&self]);
        while let Some(table) = todo.pop() {
            let own = |it: &&ModuleRow| it.public && it.table.file == self.file;
            let own = table.modules.iter().filter(own).map(|it| &*it.table);
            todo.extend(own.filter(|it| seen.insert(&*it.module)));
        }
        // (from outside there is nothing to be had of the others)
        let marked = |[outside, whole]: &[Arc<Self>; 2]| match seen.contains(&*whole.module) {
            true => ([outside.clone(), whole.clone()], true),
            false => {
                let shut = self.lacks_its_block(whole.block_path().expect("a block's"));
                ([shut, whole.clone()], false)
            }
        };
        let blocks = all.iter().map(marked).collect();
        self.modules.3 = blocks;
        self
    }

    /// The tables of all its blocks, whole if this view is; each with whether `pub` rows lead to it.
    pub(crate) fn blocks(&self) -> impl Iterator<Item = (&Arc<ModuleExports>, bool)> {
        (self.modules.3.iter()).map(|it| (&it.0[usize::from(self.whole)], it.1))
    }

    /// This table, and those of the blocks to which it leads.
    pub(crate) fn and_its_blocks(&self) -> impl Iterator<Item = &ModuleExports> {
        let in_view = self.blocks().filter(|it| self.whole || it.1);
        std::iter::once(self).chain(in_view.map(|it| &**it.0))
    }

    /// The table of the block at `path`, from outside or whole.
    pub(crate) fn block(&self, path: &str, whole: bool) -> Option<&Arc<ModuleExports>> {
        let found = (self.modules.3.iter()).find(|it| it.0[0].block_path() == Some(path));
        found.map(|it| &it.0[usize::from(whole)])
    }

    /// With nothing but the names of the blocks to which no `pub` row leads.
    pub(crate) fn with_hidden_blocks_shut(mut self) -> ModuleExports {
        let shut = |it: &Block| match (it.1, it.0[0].block_path()) {
            (false, Some(path)) => ([(); 2].map(|()| self.lacks_its_block(path)), false),
            _ => it.clone(),
        };
        self.modules.3 = self.modules.3.iter().map(shut).collect();
        self
    }

    fn lacks_its_block(&self, path: &str) -> Arc<ModuleExports> {
        let mut it = ModuleExports::of_no_text(&format!("{}.{path}", self.module), self.file);
        (it.hidden, it.block_in) = (LeftOut::of_a_part(NotCarried::All), self.module.len());
        it.into()
    }

    /// [`Self::block`], or an empty table marked as lacking rows if an interface does not have the block.
    pub(crate) fn block_or_its_lack(&self, path: &str, whole: bool) -> Arc<ModuleExports> {
        (self.block(path, whole).cloned()).unwrap_or_else(|| self.lacks_its_block(path))
    }

    /// The same from outside, for a row of another module. One that is not `pub` may lead to a hidden block: its module stands below this one.
    pub(crate) fn block_for_a_row(&self, path: &str, public: bool) -> Arc<ModuleExports> {
        let hidden = |it: &&Block| !(public || it.1) && it.0[1].block_path() == Some(path);
        match self.modules.3.iter().find(hidden) {
            Some(it) => it.0[1].outside().into(),
            None => self.block_or_its_lack(path, false),
