


























































                    con_declarers.entry(n.to_owned()).or_default().push(data);
                    data_names.insert(data, (*first).to_owned());
                .board
                .is_some_and(|b| b.con_declared_before(name, self.bound, Some(c.data)))
                first_declarer.entry((*n).to_owned()).or_insert(*item);
                for &n in cons {
                if all.iter().any(|k| k.data != c.data && self.data(k.data).is_some()))
                if let Some(first) = names.first() {
                return None;
                return Some(kept);
                self.bound.datas = self.bound.datas.max(own.id.0 + 1);
                }
                }
             the Showing of the session, worker or context that refused it: {refused}"
            !refused.parts().iter().any(foreign),
            "a constructor of `{}`",
            "Showing::of: this refusal came from ANOTHER SESSION, whose terms this arena does not hold. Print it with \
            "the own declaration is the next data id"
            "{item:?} read before it is published (scheduler readiness bug)"
            && own.id == x
            &self.own.kept,
            &self.tables.defs,
            ..self
            .con_declarers
            .find(|d| d.0 < bound.datas)?;
            .get(name)
            .get(name)?
            .is_some_and(|(id, cons)| id != c.data && cons.iter().any(|k| k.name == **name))
            .is_some_and(|ds| ds.iter().any(|&d| d.0 < bound.datas && Some(d) != except))
            .iter()
            // (the id comes into bound with the declaration, as it did for the check. After a door it lies in bound
            // already, spent, over an empty row)
            _ => Some(&row.item),
            board: None,
            bound,
            con_declarers,
            crate::error::Part::Term(shown) => shown.session.id() != self.session,
            crate::error::Part::Words(_) | crate::error::Part::Limit(_) => false,
            data_names,
            decl.id.0, self.items.bound.datas,
            expected,
            first_declarer,
            for n in names {
            if let ItemRef::Data(data) = *item {
            if let Some((_, kept)) = kept.iter().find(|it| it.0 == id) {
            if mark != sees.also || id >= bound {
            if own.decl.is_some() {
            ItemRef::Data(x) => Some(&self.data(x)?.sorts.first()?.name),
            ItemRef::Data(x) => x.0 < self.datas,
            ItemRef::Def(d) => d.0 < self.defs,
            ItemRef::Def(d) => Some(&self.def(d)?.name),
            ItemRef::Record(r) => r.0 < self.records,
            ItemRef::Record(r) => Some(&self.record(r)?.name),
            items: self.items.as_seen_by(refused),
            items: self.items.lent(),
            lent: false,
            mark,
            None => {}
            order,
            order.push(*item);
            owing,
            own,
            own_con_names: None,
            own_data: None,
            return false;
            return false;
            return None;
            return None;
            return Some(own);
            sees,
            self.bound.defs,
            self.data_names.get(d).map_or("?", String::as_str)
            self.len.fetch_max(len, Ordering::AcqRel);
            self.lent || !self.bound.includes(item) || !self.board.is_some_and(listed),
            self.own_con_names = Some((own.id, &own.cons));
            self.own_data = own.decl.as_ref();
            self.sees,
            session: self.token.id(),
            Some((item, end)) if *end <= sees.nodes => Some(item),
            Some(ItemRef::Data(_)) => return Some("a data type".into()),
            Some(ItemRef::Def(_)) => return Some("a definition".into()),
            Some(ItemRef::Record(_)) => return Some("a record".into()),
            stack,
            tables: &own.tables,
            terms: self.terms,
            || matches!(self.own.named(name), Some(Named::Cons(all))
            || self
            }
            }
            }
            }
            }
        &self,
        &self.order
        &self.tables.natives
        (datas.get(x.0 as usize)).or_else(|| self.none(ItemRef::Data(x)))
        (defs.get(d.0 as usize)).or_else(|| self.none(ItemRef::Def(d)))
        (id..self.len()).map(move |id| self.get(id))
        (records.get(r.0 as usize)).or_else(|| self.none(ItemRef::Record(r)))
        ))
        );
        );
        );
        );
        *self
        assert!(
        assert!(
        assert!(first, "#{id} published twice");
        assert!(first, "`{}` was given its body twice", self.item.name);
        assert_eq!(
        Board {
        bound: Bound,
        bound: Bound,
        crate::eval::Ev::over(self, st)
        except: Option<DataId>,
        expected: Vec<(ItemRef, u64)>,
        for (item, names, cons) in items {
        id: usize,
        if d.0 >= IDS_END {
        if let Some(own) = refused.said.own.as_deref() {
        if let Some(own) = self.own_data
        if mark != SETTLED && mark != sees.own {
        if self.len() < len {
        if self.owing.contains(&ItemRef::Def(d)) {
        Items {
        Items { lent: true, ..self }
        items: &[DeclaredNames<'_>],
        let (mark, then) = (mark.into(), OnceLock::new());
        let (shelves, len) = (cells(), Box::default());
        let (Table(rows, kept, sees, bound), id) = (self, u32::try_from(id).ok()?);
        let at = id as usize;
        let chunk = shelf[at / CHUNK % SHELF].get_or_init(cells);
        let d = self
        let datas = Table(&self.tables.datas, &[], self.sees, self.bound.datas);
        let defs = Table(
        let end = def.block.end;
        let first = chunk[at % CHUNK].set(Row { item, mark, then }).is_ok();
        let first = self.then.set(Box::new((def, end))).is_ok();
        let foreign = |part: &crate::error::Part| match part {
        let id = id as usize;
        let listed = |b: &Board| b.expected.binary_search_by_key(&item, |it| it.0).is_ok();
        let mark = row.mark.load(Ordering::Acquire);
        let mut con_declarers: BTreeMap<String, Vec<DataId>> = BTreeMap::new();
        let mut data_names: BTreeMap<DataId, String> = BTreeMap::new();
        let mut first_declarer: BTreeMap<String, ItemRef> = BTreeMap::new();
        let mut order = Vec::with_capacity(items.len());
        let name = &con.name;
        let records = Table(&self.tables.records, &[], self.sees, self.bound.records);
        let row = rows.get(id)?;
        let shelf = self.shelves[at / CHUNK / SHELF].get_or_init(cells);
        let Some(con) = decl.cons.get(c.con as usize) else {
        let Some(decl) = self.data(c.data) else {
        mark: u64,
        match item {
        match item {
        match row.then.get().map(|then| &**then) {
        match self.first_declarer(name).filter(|&by| bound.includes(by)) {
        name: &str,
        None
        owing: &'g [ItemRef],
        own: &'g Held,
        Rows { shelves, len }
        sees: Sees,
        self
        self
        self
        self
        self,
        self,
        self.0.len() as usize
        self.board = Some(board);
        self.bound
        self.con_declarers
        self.first_declarer.get(name).copied()
        self.from(0)
        self.items
        self.items.bound = bound;
        self.items.bound.datas += 1;
        self.items.own_data = Some(decl);
        self.len() == 0
        self.len.load(Ordering::Acquire)
        self.own_con_names
        self.reach(id + 1);
        self.shelves.get(id / CHUNK / SHELF)?.get()?[id / CHUNK % SHELF].get()?[id % CHUNK].get()
        self.stack
        self.tables.carried.as_deref()
        self.tables.names
        self.terms
        Showing {
        Showing {
        Some(format!(
        Table(&self.tables.defs, &[], self.sees, 0)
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
        }
        }
        }
        }
        }
        }
        };
        };
        };
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    ) -> Board {
    ) -> bool {
    ) -> impl DoubleEndedIterator<Item = Option<&'g T>> + ExactSizeIterator + Clone {
    ) -> impl DoubleEndedIterator<Item = Option<&'g T>> + ExactSizeIterator + Clone {
    ) -> Items<'g> {
    ///
    ///
    /// # Panics
    /// # Panics
    /// (`Globals::duplicate`'s): `None` if none does.
    /// [`crate::Globals::carrying`].
    /// [`crate::Globals::writing_names`].
    /// [`Items::con_name_shared`]).
    /// `docs/kernel/signatures.md` "Names", as `PreparedItem::names_free` applies it).
    /// A board for `items` (file order), each with the names it declares.
    /// again (`docs/kernel/signatures.md`, "Names"). Counts the session's installed declarations,
    /// an item of the load past the bound, and for an id whose row this task does not see (its item was refused, abandoned or
    /// board's data items before the bound by the names they DECLARED, published yet or not:
    /// bound this is (or, for the session's table lengths, already in the tables).
    /// checked in, and no unpublished cell is read. `false` for a constructor whose declaration
    /// constructor so named, in file order. Constructors of different declarations may share a
    /// Definition `d`. `None` for an id from `IDS_END` on, for what is owed (`owing`), for
    /// Each data item's first sort name, for saying "a constructor of `X`" in a duplicate error.
    /// Every constructor name an item of the board declares → the data items declaring a
    /// Every definition, sort and record name an item of the board declares → the FIRST item in
    /// exactly when the printer must write `c` by its sort, `X.c`, for the text to denote `c`
    /// file order declaring it: with `con_declarers`, the authority on duplicates among the
    /// For a printer of a refusal ([`Showing::of`]): the constructor names of the data declaration whose check was refused, with
    /// given), declares a constructor named `name`.
    /// If `refused` is another session's: its handles would name whatever this arena holds at their places.
    /// if it was checking one.
    /// In a task, if `d` is in bound but on the board and not yet published: the task reached an item before
    /// is not in bound.
    /// it was checked, which the driver's readiness rule exists to prevent. Lent to a printer ([`Showing`]), the
    /// items answer `None` there.
    /// its id, also where its derived declaration was not in view yet. Read only by [`Items::con_name_shared`], so that the
    /// lent to a printer ([`Showing`]), for which an item of the board that is not published yet is not in view
    /// load's own items, whatever order they are checked in (the rule of
    /// name, so this is a list, read for two questions: is the name taken for a later DEFINITION,
    /// on the rows of this load's items, until they are installed
    /// one more than the greatest id that has been written or spent
    /// One more than the greatest id that has been written or spent, by any hand or load.
    /// one: the refusal's terms may name its sorts and constructors, and nothing else holds them any more.
    /// or a record (if any does).
    /// refusal writes another declaration's `zero` as `X.zero` if this one declares a `zero` too, as the text at that point must.
    /// since, or kept after its id was spent).
    /// sort or record (any entry before it is), and must the printer write a constructor by its
    /// sort, `X.c` (another declaration before the reader's bound has one so named:
    /// take (an item of this session that is not of this load was left out of the list, prepared
    /// The board's items in file order (what `Globals::finish_checking` follows).
    /// the declaration whose check a refusal ended ([`Showing::of`]), and — during a two-phase load — the
    /// The first item of this board, in file order, that declares `name` as a definition, a sort
    /// The item with its body, once that has come, and the end of the body's block.
    /// The items this load was begun with, by item and serial, sorted: the only ones its workers
    /// The name of `item`; of a data declaration, its first sort's.
    /// The rows from `id` on; `None` where an id holds nothing.
    /// The same items for a printer ([`Showing`]).
    /// The same tables with a load's items, within the bound.
    /// The same view with a data task's own declaration visible at its id — and that id in bound.
    /// The same view within `bound`.
    /// The same with the data declaration that the check which ended in `refused` was checking, if it was checking
    /// The session's definitions by id: those that are settled or this hand's own, and nothing of a promise or a load under way.
    /// The session's native extensions and their bound sorts.
    /// The session's tables alone, with no load's board.
    /// the session's token, of which a refusal that shows a term takes a share
    /// These items as the check that ended in `refused` saw them: with the data declaration that it was checking,
    /// those were fixed when the load began, so the answer is the same whatever order items are
    /// what is promised and hidden: the definition whose body is to be checked next, and those promised after it
    /// What it takes to print a refusal of a check over this view, on the thread whose budget is `stack`.
    /// What item of this board before `bound` bears `name`, in the words of a duplicate error
    /// What the task of `st` may read of these items. It panics if `st` was opened for another session.
    /// Whether `item` is before this bound: prepared earlier in file order than the item whose
    /// Whether a data item of this board before `bound`, other than declaration `except` (if
    /// Whether a declaration in bound OTHER than `c`'s own has a constructor named like `c`:
    /// withdrawn, or is another hand's). ([`Items::data`] and [`Items::record`] go the same way.)
    all.try_into().ok().expect("as many")
    board: Option<&'g Board>,
    bound: Bound,
    con_declarers: BTreeMap<String, Vec<DataId>>,
    data_names: BTreeMap<DataId, String>,
    first_declarer: BTreeMap<String, ItemRef>,
    fn as_seen_by(mut self, refused: &'g crate::Error) -> Items<'g> {
    fn clone(&self) -> Self {
    fn none<T>(&self, item: ItemRef) -> Option<T> {
    len: Box<AtomicU32>,
    lent: bool,
    let all: Box<[_]> = (0..N).map(|_| OnceLock::new()).collect();
    order: Vec<ItemRef>,
    owing: &'g [ItemRef],
    own: &'g Held,
    own_con_names: Option<(DataId, &'g [ConSig])>,
    own_data: Option<&'g DataDecl>,
    pub fn carried(&self) -> Option<&'g Carried> {
    pub fn con_name_shared(&self, c: ConRef) -> bool {
    pub fn data(&self, x: DataId) -> Option<&'g DataDecl> {
    pub fn def(&self, d: DefId) -> Option<&'g Def> {
    pub fn defs(&self) -> Table<'g, Def> {
    pub fn from(
    pub fn get(self, id: usize) -> Option<&'g T> {
    pub fn is_empty(self) -> bool {
    pub fn items(&self) -> Items<'g> {
    pub fn iter(
    pub fn len(self) -> usize {
    pub fn name_of(&self, item: ItemRef) -> Option<&'g Arc<str>> {
    pub fn name_writer(&self) -> Option<NameWriter> {
    pub fn natives(&self) -> &'g crate::native::NativeBindings {
    pub fn of(self, refused: &'g crate::Error) -> Showing<'g> {
    pub fn order(&self) -> &[ItemRef] {
    pub fn record(&self, r: RecordId) -> Option<&'g RecordDecl> {
    pub fn stack(&self) -> crate::StackBudget {
    pub fn terms(&self) -> &'g crate::syntax::Terms {
    pub(crate) &'g [(u32, T)],
    pub(crate) &'g Rows<T>,
    pub(crate) also: u64,
    pub(crate) datas: u32,
    pub(crate) defs: u32,
    pub(crate) expected: Vec<(ItemRef, u64)>,
    pub(crate) fn bound(&self) -> Bound {
    pub(crate) fn con_declared_before(
    pub(crate) fn describe_holder(&self, name: &str, bound: Bound) -> Option<String> {
    pub(crate) fn ev_in<'e, 'v>(&'e self, st: &crate::value::Store<'v>) -> crate::eval::Ev<'e, 'v> {
    pub(crate) fn first_declarer(&self, name: &str) -> Option<ItemRef> {
    pub(crate) fn get(&self, id: u32) -> Option<&Row<T>> {
    pub(crate) fn give(&self, def: Def) {
    pub(crate) fn includes(self, item: ItemRef) -> bool {
    pub(crate) fn len(&self) -> u32 {
    pub(crate) fn lent(self) -> Items<'g> {
    pub(crate) fn new(
    pub(crate) fn new() -> Rows<T> {
    pub(crate) fn of_tables(
    pub(crate) fn on_board(mut self, board: &'g Board) -> Items<'g> {
    pub(crate) fn reach(&self, len: u32) {
    pub(crate) fn set(&self, id: u32, item: T, mark: u64) {
    pub(crate) fn showing(&self, stack: crate::StackBudget) -> Showing<'g> {
    pub(crate) fn with_own_data(mut self, decl: &'g DataDecl) -> View<'g> {
    pub(crate) fn within(mut self, bound: Bound) -> View<'g> {
    pub(crate) item: T,
    pub(crate) items: Items<'g>,
    pub(crate) items: Items<'g>,
    pub(crate) mark: AtomicU64,
    pub(crate) mark: u64,
    pub(crate) nodes: u32,
    pub(crate) own: u64,
    pub(crate) records: u32,
    pub(crate) Sees,
    pub(crate) session: crate::value::SessionId,
    pub(crate) stack: crate::StackBudget,
    pub(crate) tables: &'g Tables,
    pub(crate) terms: &'g crate::syntax::Terms,
    pub(crate) terms: &'g crate::syntax::Terms,
    pub(crate) token: &'g crate::value::SessionToken,
    pub(crate) u32,
    sees: Sees,
    shelves: Cells<Cells<Cells<Row<T>, CHUNK>, SHELF>, SHELVES>,
    then: OnceLock<Box<(T, u32)>>,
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
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A task — one front-door check, or one item of a whole-file load — reads other items only
//! and installed afterward, in file order (`Globals::finish_checking`). A walk over a data
//! can reach is published before the task starts — `Globals::trace_within_mentions` is that
//! declaration additionally sees that declaration, derived but unpublished, at its own id.
//! items are written there as they are checked, on whatever thread checks them, under the mark of the load's [`Board`],
//! Nothing here spawns a thread or waits: the rows are `OnceLock`s, a reader of a load's
//! prepared before it), so a verdict never depends on what else has been checked by then.
//! rule's premise, checked on every admission in debug builds), and it panics rather than block.
//! through [`Items`]: the session's tables of write-once rows, each marked with who may read it. A two-phase load's
//! unwritten row is a scheduler bug (the driver's readiness rule guarantees every item a task
//! What a checking task sees of the session's admitted items (`docs/parallelism.md`, stage two).
//! Which of a load's items exist for a task is fixed when its item is prepared ([`Bound`]: everything
/// An item that has passed its check.
/// borrow of the tables.
/// data declaration if it is one, within the task's [`Bound`]. `Copy`; lives as long as the
/// definition / sort / record names, and its constructor names.
/// Everything a task reads: the term arena it works in (the session's, or a task's scratch over
/// for the session's printers.
/// How a printer writes a name into the format that it prints for (`Globals::writing_names`). The kernel only keeps it
/// is checked or evaluated through it. It is the `Showing` of whatever refused: [`crate::Globals::showing`] after one
/// issued before its item (outside a load: the
/// kept, the marks that it sees, and its bound.
/// of a session's admitting calls, [`crate::globals::Worker::last_check`] after a worker's check.
/// On a row of a promise ([`crate::Globals::promise`]), until it is installed.
/// On a row that every reader sees. A settled item mentions settled items alone.
/// On a row that no reader sees. Every greater mark is that of one holder: a hand's [`Held`] or a load's [`Board`].
/// run unchanged inside `Globals` (one item after another) and on a worker thread of a
/// session's table lengths). The existence tests and the "(N admitted)" messages read these.
/// that ends past `nodes` has not come yet.
/// The checked items of one kind, by id. Each row is written once, by any thread, while others read.
/// The checks of `data.rs` and `record.rs` and the doors are written against this, so that they
/// The items a task can read: the session's tables, the load's board if any, the task's own
/// The items of one kind as a reader sees them, by id ([`crate::Globals::defs`]): the rows, the promised items with the bodies that the reader has
/// the items that it had in view, and the stack budget of the thread that checked. It lends them for reading: nothing
/// The names one item of a board declares, as [`Board::new`] takes them: the item, its
/// the shared arena), the items with the tables that they lie in, and the session's identity.
/// The tables' ids end below it (`Globals::draw`).
/// two-phase load (`Checking::worker`).
/// What a reader sees besides the settled rows: those under the mark `own`, and those under `also` within its bound. A body
/// What a session carries for its front end ([`crate::Globals::carrying`]).
/// What it takes to print the terms that a refusal shows ([`crate::Error::parts`]): the arena that the check wrote to,
/// What one two-phase load is to check. Its workers write each item's row under [`Board::mark`].
/// Which unsettled items exist for a task: the ids of definitions, data declarations and records
const CHUNK: usize = 256;
const SHELF: usize = 2048;
const SHELVES: usize = IDS_END as usize / CHUNK / SHELF;
fn cells<T, const N: usize>() -> Cells<T, N> {
impl Board {
impl Bound {
impl Items<'_> {
impl Row<Def> {
impl<'g, T> Table<'g, T> {
impl<'g> Items<'g> {
impl<'g> Showing<'g> {
impl<'g> View<'g> {
impl<T> Clone for Table<'_, T> {
impl<T> Copy for Table<'_, T> {}
impl<T> Rows<T> {
pub struct Board {
pub struct Items<'g> {
pub struct Showing<'g> {
pub struct Table<'g, T>(
pub type Carried = dyn std::any::Any + Send + Sync;
pub type NameWriter = for<'s> fn(&'s str) -> std::borrow::Cow<'s, str>;
pub(crate) const IDS_END: u32 = 1 << 31;
pub(crate) const NOBODY: u64 = 2;
pub(crate) const PROMISED: u64 = 1;
pub(crate) const SETTLED: u64 = 0;
pub(crate) struct Bound {
pub(crate) struct Row<T> {
pub(crate) struct Rows<T> {
pub(crate) struct Sees {
pub(crate) struct View<'g> {
pub(crate) type DeclaredNames<'a> = (ItemRef, Vec<&'a str>, Vec<&'a str>);
type Cells<T, const N: usize> = Box<[OnceLock<T>; N]>;
use crate::data::{ConSig, DataDecl};
use crate::globals::{Def, Held, ItemRef, Named, Tables};
use crate::record::RecordDecl;
use crate::syntax::{ConRef, DataId, DefId, RecordId};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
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
