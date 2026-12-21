// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of globals, the resolution table and the scope checker's errors.

use super::*;
use crate::carried::shelf::Shelf;

/// A source file known to the session.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct FileId(pub u32);

/// Where a name is bound.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct Site {
    pub file: FileId,
    pub span: Span,
}

/// What a global name denotes, as far as scope checking cares.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum GlobalKind {
    Def,
    Sort,
    /// a constructor of the given sort
    Con {
        sort: GlobalId,
    },
    Record,
    /// the projection function `R.f` of a record's field, with the fixity the record's body
    /// declared for it, if any (an `open` gives it to the name it brings in)
    Field {
        record: GlobalId,
        index: u32,
        fixity: Option<Fixity>,
        /// marked `pub`. A field that is not can be named, and a value of its record made, only in the record's
        /// module and the modules below it
        public: bool,
        /// If an `open` line stands under it: whether that is marked `pub`. Where the record has no field `x`, `r.x` means `r.f.x` for this field `f`:
        /// in the record's module and the modules below it, and everywhere if the line is `pub`.
        opened: Option<bool>,
    },
    /// a `where`-bound definition lifted to top level
    Lifted,
    /// a `ruleset`: a name for a list of lemmas, which the kernel never hears of
    Set,
    /// `unfolding K = (f, g)`: a name for a symbol of the kernel's, which is no term
    Bundle,
    /// a tactic: a name for Rust code of the elaborator, which the kernel never hears of. At the head of an application the name
    /// takes the items after it by the tactic's shapes, which are these, and then its options ([`crate::tactic`]); it is no term.
    Tactic(&'static [crate::tactic::Shape], crate::tactic::Besides),
}

impl GlobalKind {
    /// Whether its name may stand on an `unfolding` line.
    pub(crate) fn may_be_unfolded(self) -> bool {
        matches!(self, GlobalKind::Def | GlobalKind::Bundle)
    }
}

/// One admitted global, as far as scope checking needs to know it (the session keeps the rest:
/// its kernel identity, type, level and implicit parameters, the modules it was declared in).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobalEntry {
    pub name: String,
    pub kind: GlobalKind,
    pub site: Site,
}

/// The session's table of globals; [`GlobalId`] indexes `entries`. The session enters rows in it. Whoever reads it for a scope check, or for a
/// plug-in, reads it through [`Looks`], which records each look: its fields and its reading functions are on the lists of
/// `crates/antt-elab/clippy.toml`.
#[allow(
    clippy::disallowed_fields,
    reason = "the type's own declaration: what is derived for it reads its fields. (An `expect` is not handed on to what is derived)"
)]
#[derive(Clone, Debug, Default)]
pub struct GlobalTable {
    /// the id of the first of `entries`
    first: u32,
    /// the rows that were set aside for all threads ([`GlobalTable::set_aside`])
    below: Option<Arc<crate::sparse::Parts<GlobalTable>>>,
    shelves: Arc<crate::sparse::Parts<Shelf>>,
    pub entries: Vec<GlobalEntry>,
    /// by data type, the definitions that antt has derived for it (`Y.diag`, `Y.ap_c`, …: s6 §6.7), which are rows of no table. A type has
    /// not all of them, and which it has goes by its declaration. Filled by the session when the type is admitted, and from a loaded
    /// module's artifact. A type that has none, or is not admitted yet, has no entry
    pub derived_for: std::collections::BTreeMap<GlobalId, Vec<crate::ast::Derived>>,
    /// the definitions that are marked `pattern`. Filled where they are declared, and from a loaded module's artifact
    pub patterns: std::collections::BTreeSet<GlobalId>,
    /// likewise those that are marked `instance`
    pub instances: std::collections::BTreeSet<GlobalId>,
    /// the constructors and fields among `entries`, kept by `push` and `cut_back`: nothing else may write `entries`
    members: std::collections::BTreeSet<Member>,
}

/// Whose it is, a hash of its name, and its row.
type Member = (GlobalId, u64, GlobalId);

fn hash_of(name: &str) -> u64 {
    std::hash::BuildHasher::hash_one(&antt_terms::store::FixedState::default(), name)
}

impl GlobalEntry {
    fn as_a_member(&self, row: GlobalId) -> Option<Member> {
        match self.kind {
            GlobalKind::Con { sort: of } | GlobalKind::Field { record: of, .. } => {
                Some((of, hash_of(antt_text::names::bare(&self.name)), row))
            }
            _ => None,
        }
    }
}

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the table's own code"
)]
impl GlobalTable {
    /// Of `globals`, those with members written after a dot (`R.f`, `Y.diag`): records and data sorts.
    pub fn namespaces(&self, globals: impl Iterator<Item = GlobalId>) -> Set<GlobalId> {
        globals
            .filter(|g| match self.shelf(*g) {
                Some(shelf) => shelf.is_a_record(*g),
                None => (self.entry(*g))
                    .is_some_and(|e| matches!(e.kind, GlobalKind::Record | GlobalKind::Sort)),
            })
            .collect()
    }

    #[inline]
    fn shelf(&self, g: GlobalId) -> Option<&Shelf> {
        crate::elab::parts::shelf_with(&self.shelves, g)
    }

    pub(crate) fn shelves(&mut self, shelf: &Arc<Shelf>) {
        self.shelves.add(shelf.ids(), shelf);
    }

    /// The file that declares `g`.
    pub(crate) fn file_of(&self, g: GlobalId) -> FileId {
        (self.shelf(g)).map_or_else(|| self.get(g).site.file, Shelf::file)
    }

    /// The rows of the cluster of `g`, if that is on a shelf.
    fn shelved_with(&self, g: GlobalId) -> Option<impl Iterator<Item = (GlobalId, &GlobalEntry)>> {
        let shelf = self.shelf(g)?;
        Some(shelf.with(g).map(|it| (it, &shelf.row(it).entry)))
    }

    pub fn push(&mut self, e: GlobalEntry) -> GlobalId {
        let row = GlobalId(self.len() as u32);
        assert!(
            row.0 < crate::elab::parts::end_of_ids(self.first),
            "a fault in antt, not in your text: too many names came in at once for several threads. Try -j 1, and please report this"
        );
        self.members.extend(e.as_a_member(row));
        self.entries.push(e);
        row
    }

    /// The constructors or fields of `owner` in its part, in the table's order. `named`: those whose name may be this, so compare the names.
    fn members(&self, owner: GlobalId, named: Option<&str>) -> Vec<(GlobalId, &GlobalEntry)> {
        if let Some(rows) = self.shelved_with(owner) {
            let its =
                |(g, e): &(_, &GlobalEntry)| e.as_a_member(*g).is_some_and(|it| it.0 == owner);
            return rows.filter(its).collect();
        }
        let (part, hash) = (self.with(owner), named.map(hash_of));
        let from = (owner, hash.unwrap_or(0), GlobalId(0));
        let to = (owner, hash.unwrap_or(u64::MAX), GlobalId(u32::MAX));
        let row = |it: &Member| (it.2, &part.entries[(it.2.0 - part.first) as usize]);
        let mut found: Vec<_> = part.members.range(from..=to).map(row).collect();
        found.sort_unstable_by_key(|it| it.0);
        found
    }

    /// The part that holds the row `g`, with what is kept by that row.
    #[inline]
    pub(crate) fn with(&self, g: GlobalId) -> &GlobalTable {
        match &self.below {
            Some(below) if g.0.wrapping_sub(self.first) as usize >= self.entries.len() => {
                below.with(g.0).unwrap_or(self)
            }
            _ => self,
        }
    }

    #[inline]
    pub fn entry(&self, g: GlobalId) -> Option<&GlobalEntry> {
        let part = self.with(g);
        (part.entries.get(g.0.wrapping_sub(part.first) as usize))
            .or_else(|| Some(&self.shelf(g)?.row(g).entry))
    }

    /// The rows from `g` to the end of its part; of a row on a shelf, those of its cluster.
    pub(crate) fn from(&self, g: GlobalId) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        let part = self.with(g);
        let here = part.entries.get(g.0.wrapping_sub(part.first) as usize..);
        let shelved = self.shelved_with(g);
        let here = (g.0..).map(GlobalId).zip(here.unwrap_or_default());
        here.chain(shelved.into_iter().flatten())
    }

    /// The rows of this part.
    fn here(&self) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        (self.first..).map(GlobalId).zip(&self.entries)
    }

    /// Every row that is on no shelf.
    pub(crate) fn all(&self) -> impl Iterator<Item = (GlobalId, &GlobalEntry)> {
        let parts = (self.below.iter().flat_map(|below| below.from(0))).chain([self]);
        parts.flat_map(GlobalTable::here)
    }

    pub(crate) fn is_a_pattern(&self, g: GlobalId) -> bool {
        match self.shelf(g) {
            Some(shelf) => shelf.is_a_pattern(g),
            None => self.with(g).patterns.contains(&g),
        }
    }

    pub(crate) fn is_an_instance(&self, g: GlobalId) -> bool {
        match self.shelf(g) {
            Some(shelf) => shelf.is_an_instance(g),
            None => self.with(g).instances.contains(&g),
        }
    }

    /// An empty part over the same rows, whose first id is `first`.
    pub(crate) fn beside(&mut self, first: u32) -> GlobalTable {
        GlobalTable {
            first,
            below: Some(Arc::clone(self.below.get_or_insert_default())),
            shelves: Arc::clone(&self.shelves),
            ..GlobalTable::default()
        }
    }

    /// The rows so far are for all threads to read from now on, and the table goes on at `next`.
    pub(crate) fn set_aside(&mut self, next: u32) {
        let fresh = self.beside(next);
        let mut part = std::mem::replace(self, fresh);
        let below = part.below.take().expect("just made");
        if !part.entries.is_empty() {
            crate::hash::fit(&mut part.entries);
            below.add(part.first..part.len() as u32, &Arc::new(part));
        } else {
            assert!(part.derived_for.is_empty() && part.patterns.is_empty());
            assert!(part.instances.is_empty());
        }
    }

    /// Takes out the rows from number `len` on, and their marks.
    pub(crate) fn cut_back(&mut self, len: usize) {
        let gone = self.entries.drain(len - self.first as usize..);
        for (row, e) in (len as u32..).zip(gone) {
            _ = (e.as_a_member(GlobalId(row))).map(|it| self.members.remove(&it));
        }
        self.patterns.split_off(&GlobalId(len as u32));
        self.instances.split_off(&GlobalId(len as u32));
    }

    /// How many rows there are: what [`GlobalTable::rewind`] goes back to.
    pub fn len(&self) -> usize {
        self.first as usize + self.entries.len()
    }

    /// Takes out every row from number `len` on: those that a scope check with [`NamesOnly`] entered.
    pub fn rewind(&mut self, len: usize) {
        self.cut_back(len);
        assert!(
            (self.derived_for.keys()).all(|owner| (owner.0 as usize) < len),
            "internal error: a row that has members was taken out of the table of globals; this is a bug in antt, not in the file being checked: please report this"
        );
    }

    /// `g` is marked `instance`.
    pub(crate) fn mark_instance(&mut self, g: GlobalId) {
        self.instances.insert(g);
    }

    /// `g` is marked `pattern`.
    pub(crate) fn mark_pattern(&mut self, g: GlobalId) {
        self.patterns.insert(g);
    }

    /// The marks `pattern` and `instance` of the definitions or the set `names` of a refused group, under the ids that [`enter_unscoped`] is about to give them. (Ahead, since the session copies the mark as it enters the rows.)
    pub(crate) fn mark_ahead(
        &mut self,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        (pattern, instance): (bool, bool),
    ) {
        if (names.iter()).all(|it| matches!(it.1, GlobalKind::Def | GlobalKind::Set)) {
            let next = self.len() as u32;
            let ids = (0..names.len() as u32).map(|k| GlobalId(next + k));
            self.patterns.extend(ids.clone().filter(|_| pattern));
            self.instances.extend(ids.filter(|_| instance));
        }
    }

    pub fn get(&self, g: GlobalId) -> &GlobalEntry {
        self.entry(g).expect("a row of the table of globals")
    }
}

/// What a look at a row through [`Looks`] hands out: all of the row that a scope check, or what a plug-in builds, may go by.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Row<'g> {
    pub name: &'g str,
    pub kind: GlobalKind,
}

/// What was looked at through a [`Looks`]. A module's checked file holds a read for each mark that is of another
/// module's item, so the file is taken again only while all that was looked at stands. (A mark that was made for printing counts only if something is printed.)
#[derive(Debug, Default)]
pub(crate) struct LookedAt {
    /// the rows that were looked at. (There is one of these for each group that a plug-in submits, so it must not grow with the session's table.)
    rows: std::cell::RefCell<Set<GlobalId>>,
    /// the items whose members [`Looks::again`] has put among `rows`
    with_members: std::cell::RefCell<Set<GlobalId>>,
    /// the rows that were looked at under [`LookedAt::for_what_is_printed`]
    for_prints: std::cell::RefCell<Set<GlobalId>>,
}

impl LookedAt {
    pub(crate) fn row(&self, g: GlobalId) {
        self.rows.borrow_mut().insert(g);
    }

    /// The rows that were looked at, in the order of their ids.
    pub(crate) fn rows(&self) -> Vec<GlobalId> {
        self.rows.borrow().sorted().copied().collect()
    }

    /// Runs `work`, whose result is used only for printing. Its looks are kept apart until [`LookedAt::something_is_printed`].
    pub(crate) fn for_what_is_printed<R>(&self, work: impl FnOnce() -> R) -> R {
        let before = (self.rows.take(), self.with_members.take());
        let made = work();
        self.with_members.replace(before.1);
        let looked = self.rows.replace(before.0);
        self.for_prints.borrow_mut().absorb_copies(&looked);
        made
    }

    /// The looks that were kept apart count like the others.
    pub(crate) fn something_is_printed(&self) {
        (self.rows.borrow_mut()).absorb_copies(&self.for_prints.borrow());
    }

    /// Add what `other` holds.
    pub(crate) fn absorb(&self, other: &LookedAt) {
