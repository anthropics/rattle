// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a checking task sees of the session's admitted items (`docs/parallelism.md`, stage two).
//!
//! A task — one front-door check, or one item of a whole-file load — reads other items only
//! through [`Items`]: the session's tables of write-once rows, each marked with who may read it. A two-phase load's
//! items are written there as they are checked, on whatever thread checks them, under the mark of the load's [`Board`],
//! and installed afterward, in file order (`Globals::finish_checking`). A walk over a data
//! declaration additionally sees that declaration, derived but unpublished, at its own id.
//! Which of a load's items exist for a task is fixed when its item is prepared ([`Bound`]: everything
//! prepared before it), so a verdict never depends on what else has been checked by then.
//!
//! Nothing here spawns a thread or waits: the rows are `OnceLock`s, a reader of a load's
//! unwritten row is a scheduler bug (the driver's readiness rule guarantees every item a task
//! can reach is published before the task starts — `Globals::trace_within_mentions` is that
//! rule's premise, checked on every admission in debug builds), and it panics rather than block.

use crate::data::{ConSig, DataDecl};
use crate::globals::{Def, Held, ItemRef, Named, Tables};
use crate::record::RecordDecl;
use crate::syntax::{ConRef, DataId, DefId, RecordId};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

/// Which unsettled items exist for a task: the ids of definitions, data declarations and records
/// issued before its item (outside a load: the
/// session's table lengths). The existence tests and the "(N admitted)" messages read these.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct Bound {
    pub(crate) defs: u32,
    pub(crate) datas: u32,
    pub(crate) records: u32,
}

impl Bound {
    /// Whether `item` is before this bound: prepared earlier in file order than the item whose
    /// bound this is (or, for the session's table lengths, already in the tables).
    pub(crate) fn includes(self, item: ItemRef) -> bool {
        match item {
            ItemRef::Def(d) => d.0 < self.defs,
            ItemRef::Data(x) => x.0 < self.datas,
            ItemRef::Record(r) => r.0 < self.records,
        }
    }
}

/// What one two-phase load is to check. Its workers write each item's row under [`Board::mark`].
#[derive(Debug)]
pub struct Board {
    /// on the rows of this load's items, until they are installed
    pub(crate) mark: u64,
    /// The items this load was begun with, by item and serial, sorted: the only ones its workers
    /// take (an item of this session that is not of this load was left out of the list, prepared
    /// since, or kept after its id was spent).
    pub(crate) expected: Vec<(ItemRef, u64)>,
    /// The board's items in file order (what `Globals::finish_checking` follows).
    order: Vec<ItemRef>,
    /// Every definition, sort and record name an item of the board declares → the FIRST item in
    /// file order declaring it: with `con_declarers`, the authority on duplicates among the
    /// load's own items, whatever order they are checked in (the rule of
    /// `docs/kernel/signatures.md` "Names", as `PreparedItem::names_free` applies it).
    first_declarer: BTreeMap<String, ItemRef>,
    /// Every constructor name an item of the board declares → the data items declaring a
    /// constructor so named, in file order. Constructors of different declarations may share a
    /// name, so this is a list, read for two questions: is the name taken for a later DEFINITION,
    /// sort or record (any entry before it is), and must the printer write a constructor by its
    /// sort, `X.c` (another declaration before the reader's bound has one so named:
    /// [`Items::con_name_shared`]).
    con_declarers: BTreeMap<String, Vec<DataId>>,
    /// Each data item's first sort name, for saying "a constructor of `X`" in a duplicate error.
    data_names: BTreeMap<DataId, String>,
}

/// The names one item of a board declares, as [`Board::new`] takes them: the item, its
/// definition / sort / record names, and its constructor names.
pub(crate) type DeclaredNames<'a> = (ItemRef, Vec<&'a str>, Vec<&'a str>);

impl Board {
    /// A board for `items` (file order), each with the names it declares.
    pub(crate) fn new(
        items: &[DeclaredNames<'_>],
        mark: u64,
        expected: Vec<(ItemRef, u64)>,
    ) -> Board {
        let mut first_declarer: BTreeMap<String, ItemRef> = BTreeMap::new();
        let mut con_declarers: BTreeMap<String, Vec<DataId>> = BTreeMap::new();
        let mut data_names: BTreeMap<DataId, String> = BTreeMap::new();
        let mut order = Vec::with_capacity(items.len());
        for (item, names, cons) in items {
            for n in names {
                first_declarer.entry((*n).to_owned()).or_insert(*item);
            }
            if let ItemRef::Data(data) = *item {
                for &n in cons {
                    con_declarers.entry(n.to_owned()).or_default().push(data);
                }
                if let Some(first) = names.first() {
                    data_names.insert(data, (*first).to_owned());
                }
            }
            order.push(*item);
        }
        Board {
            mark,
            expected,
            order,
            first_declarer,
            con_declarers,
            data_names,
        }
    }

    /// What item of this board before `bound` bears `name`, in the words of a duplicate error
    /// (`Globals::duplicate`'s): `None` if none does.
    #[cold]
    pub(crate) fn describe_holder(&self, name: &str, bound: Bound) -> Option<String> {
        match self.first_declarer(name).filter(|&by| bound.includes(by)) {
            Some(ItemRef::Def(_)) => return Some("a definition".into()),
            Some(ItemRef::Data(_)) => return Some("a data type".into()),
            Some(ItemRef::Record(_)) => return Some("a record".into()),
            None => {}
        }
        let d = self
            .con_declarers
            .get(name)?
            .iter()
            .find(|d| d.0 < bound.datas)?;
        Some(format!(
            "a constructor of `{}`",
            self.data_names.get(d).map_or("?", String::as_str)
        ))
    }

    pub fn order(&self) -> &[ItemRef] {
        &self.order
    }

    /// The first item of this board, in file order, that declares `name` as a definition, a sort
    /// or a record (if any does).
    pub(crate) fn first_declarer(&self, name: &str) -> Option<ItemRef> {
        self.first_declarer.get(name).copied()
    }

    /// Whether a data item of this board before `bound`, other than declaration `except` (if
    /// given), declares a constructor named `name`.
    pub(crate) fn con_declared_before(
        &self,
        name: &str,
        bound: Bound,
        except: Option<DataId>,
    ) -> bool {
        self.con_declarers
            .get(name)
            .is_some_and(|ds| ds.iter().any(|&d| d.0 < bound.datas && Some(d) != except))
    }
}

/// On a row that every reader sees. A settled item mentions settled items alone.
pub(crate) const SETTLED: u64 = 0;
/// On a row of a promise ([`crate::Globals::promise`]), until it is installed.
pub(crate) const PROMISED: u64 = 1;
/// On a row that no reader sees. Every greater mark is that of one holder: a hand's [`Held`] or a load's [`Board`].
pub(crate) const NOBODY: u64 = 2;

/// An item that has passed its check.
#[derive(Debug)]
pub(crate) struct Row<T> {
    pub(crate) item: T,
    pub(crate) mark: AtomicU64,
    /// The item with its body, once that has come, and the end of the body's block.
    then: OnceLock<Box<(T, u32)>>,
}

impl Row<Def> {
    pub(crate) fn give(&self, def: Def) {
        let end = def.block.end;
        let first = self.then.set(Box::new((def, end))).is_ok();
        assert!(first, "`{}` was given its body twice", self.item.name);
    }
}

const CHUNK: usize = 256;
const SHELF: usize = 2048;
const SHELVES: usize = IDS_END as usize / CHUNK / SHELF;
type Cells<T, const N: usize> = Box<[OnceLock<T>; N]>;

fn cells<T, const N: usize>() -> Cells<T, N> {
    let all: Box<[_]> = (0..N).map(|_| OnceLock::new()).collect();
    all.try_into().ok().expect("as many")
}

/// The checked items of one kind, by id. Each row is written once, by any thread, while others read.
#[derive(Debug)]
pub(crate) struct Rows<T> {
    shelves: Cells<Cells<Cells<Row<T>, CHUNK>, SHELF>, SHELVES>,
    /// one more than the greatest id that has been written or spent
    len: Box<AtomicU32>,
}

impl<T> Rows<T> {
    pub(crate) fn new() -> Rows<T> {
        let (shelves, len) = (cells(), Box::default());
        Rows { shelves, len }
    }

    #[inline(always)]
    pub(crate) fn get(&self, id: u32) -> Option<&Row<T>> {
        let id = id as usize;
        self.shelves.get(id / CHUNK / SHELF)?.get()?[id / CHUNK % SHELF].get()?[id % CHUNK].get()
    }

    pub(crate) fn set(&self, id: u32, item: T, mark: u64) {
        let at = id as usize;
        let shelf = self.shelves[at / CHUNK / SHELF].get_or_init(cells);
        let chunk = shelf[at / CHUNK % SHELF].get_or_init(cells);
        let (mark, then) = (mark.into(), OnceLock::new());
        let first = chunk[at % CHUNK].set(Row { item, mark, then }).is_ok();
        assert!(first, "#{id} published twice");
        self.reach(id + 1);
    }

    pub(crate) fn len(&self) -> u32 {
        self.len.load(Ordering::Acquire)
    }

    pub(crate) fn reach(&self, len: u32) {
        if self.len() < len {
            self.len.fetch_max(len, Ordering::AcqRel);
        }
    }
}

/// What a reader sees besides the settled rows: those under the mark `own`, and those under `also` within its bound. A body
/// that ends past `nodes` has not come yet.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sees {
    pub(crate) own: u64,
    pub(crate) also: u64,
    pub(crate) nodes: u32,
}

/// The items of one kind as a reader sees them, by id ([`crate::Globals::defs`]): the rows, the promised items with the bodies that the reader has
/// kept, the marks that it sees, and its bound.
#[derive(Debug)]
pub struct Table<'g, T>(
    pub(crate) &'g Rows<T>,
    pub(crate) &'g [(u32, T)],
    pub(crate) Sees,
    pub(crate) u32,
);

impl<T> Clone for Table<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Table<'_, T> {}

impl<'g, T> Table<'g, T> {
    /// One more than the greatest id that has been written or spent, by any hand or load.
    pub fn len(self) -> usize {
        self.0.len() as usize
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    pub fn get(self, id: usize) -> Option<&'g T> {
        let (Table(rows, kept, sees, bound), id) = (self, u32::try_from(id).ok()?);
        let row = rows.get(id)?;
        let mark = row.mark.load(Ordering::Acquire);
        if mark != SETTLED && mark != sees.own {
            if mark != sees.also || id >= bound {
                return None;
            }
            if let Some((_, kept)) = kept.iter().find(|it| it.0 == id) {
                return Some(kept);
            }
        }
        match row.then.get().map(|then| &**then) {
            Some((item, end)) if *end <= sees.nodes => Some(item),
            _ => Some(&row.item),
        }
    }

    /// The rows from `id` on; `None` where an id holds nothing.
    pub fn from(
        self,
        id: usize,
