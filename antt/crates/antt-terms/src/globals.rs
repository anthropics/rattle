// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals` — a session's state and its doors (`docs/kernel/interface.md`).
//!
//! The tables of admitted items, the term arena they are built in, and `add_definition`, which puts
//! a candidate to the kernel behind the session and publishes it immutably or not at all
//! (`docs/soundness-ledger.md` I1: one front door, atomic admission), with the doors like it.

use crate::behind::{Asked, Behind, Said};
use crate::data::{DataDecl, DataSig, NotDerived};
use crate::error::{Error, ErrorKind};
use crate::eval::Ev;
use crate::published::{Board, Bound, IDS_END, Items, Rows, Sees, Showing, Table, View};
use crate::published::{NOBODY, PROMISED, SETTLED};
use crate::record::{RecordDecl, RecordSig};
use crate::scope::{Place, Vars};
use crate::stack::StackBudget;
use crate::store::Tables as _;
use crate::store::{FixedState, Limits, ResourceLimitExceeded};
use crate::syntax::{Block, ConRef, DataId, DefId, RecordId, SortRef, Terms, TmId};
use crate::trace::{TaskState, Trace};
use crate::trust::{Admission, TrustedAdmission};
use crate::value::Store;
use crate::value::{SessionId, SessionToken};
use std::cell::Cell;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::BuildHasher;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard};

/// An admitted definition `name {α₁ … αₙ} : ty = body` — or, admitted through
/// [`Globals::add_assumed_definition`] or [`Globals::add_sealed_definition`],
/// `name {α₁ … αₙ} : ty` with no body. Immutable once published, but for [`Globals::give_body`].
#[derive(Debug)]
pub struct Def {
    pub name: Arc<str>,
    /// Number of prenex level parameters `n`; references supply exactly `n` level arguments.
    pub level_params: u32,
    /// Their names as declared — for printing only; positions are what count.
    pub level_names: Arc<[Arc<str>]>,
    pub ty: TmId,
    pub body: DefBody,
    /// The final range of the term arena that was open when this definition was prepared, or was given its body. `ty`,
    /// `body` and all they reach lie below its end, in it or in an older block (`syntax::Block`).
    pub block: Block,
    /// What checking this definition read of other admitted items (`docs/parallelism.md`): the
    /// interfaces it mentioned and the bodies it looked through.
    /// A verdict cache is keyed on this.
    pub trace: Trace,
    /// Every other item this definition's terms mention ([`ItemRef`]): its static dependencies,
    /// fixed when it was prepared or given its body. What its check actually read (`trace`) stays within these,
    /// the items THEY mention, transitively, and the built-in prelude
    /// ([`Globals::trace_within_mentions`]).
    pub mentions: Vec<ItemRef>,
    /// How it entered the session: checked, assumed by its type alone, or taken on trust
    /// (`crate::trust::Admission`).
    pub admission: Admission,
    /// Where conversion meets two different definitions, it unfolds first the one with the greater number here, and of
    /// two with one number the one that was prepared later. The number is the caller's ([`Globals::set_unfold_rank`]).
    /// Either choice only unfolds a definition. For terms with nothing open in them the number decides only what a
    /// comparison costs, and so what meets a limit. With a metavariable open it
    /// can also decide which of several convertible solutions is found.
    pub unfold_rank: u128,
    /// [`Globals::set_home`]
    pub home: u32,
}

/// What stands behind a definition's name when it is unfolded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefBody {
    /// The body the kernel checked against the type (`Globals::add_definition`).
    Checked(TmId),
    /// No body: the definition was admitted by its TYPE alone (`Globals::add_assumed_definition`;
    /// the type checked, unless the definition was installed on trust) and is a rigid head wherever it is met — nothing
    /// unfolds it, conversion compares it by the variable rule. The one
    /// entry of this kind the kernel has. A front end makes one for a declared axiom (`axiom f : T`, in
    /// the surface language and in core text), and the elaborator also for a declaration with holes
    /// under `antt check --allow-holes` (`docs/kernel/interface.md`).
    Assumed,
    /// No body either, and the same rigid head: a SEALED constant
    /// (`Globals::add_sealed_definition`). Its type is `A [ψ ↦ u]` with `ψ` a conjunction of
    /// proposition symbols, so `out_s` of it is `u` where they are assumed and stuck elsewhere. A
    /// REFERENCE to it is read as that `out_s`, and has the type `A`. It
    /// is no assumption: its type shows an element of itself, `in_s u`, once every symbol is read as ⊤
    /// (`docs/kernel/sealed.md`).
    Sealed,
    /// No body: a PROPOSITION SYMBOL (`Globals::add_symbol`), an element of `𝔽` that is written
    /// `Υ` and its name. What it holds is its BOUND, a conjunction of symbols declared before it:
    /// whatever entails the symbol entails the bound (`docs/kernel/sealed.md`, "The symbol").
    Symbol(TmId),
    /// A body that is NOT HERE YET. Either the definition came in on trust by its type alone
    /// ([`Globals::prepare_withheld_definition`]), and [`Globals::give_body`] makes it `Checked`, once; or it OWES its body ([`Globals::add_owing`]). No rule sees this
    /// kind: what asks for the body stops as at a limit ([`DefBody::term`]), with no answer.
    Withheld,
}

impl DefBody {
    /// The checked body, if there is one. Where it is withheld, this unwinds as at a limit ([`crate::store::Resource::Body`]).
    pub fn term(self) -> Option<TmId> {
        match self {
            DefBody::Checked(t) => Some(t),
            DefBody::Assumed | DefBody::Sealed | DefBody::Symbol(_) => None,
            DefBody::Withheld => crate::store::raise_loudly(crate::store::Resource::Body, 0, 0),
        }
    }
    /// The term that the entry holds beside its type: a checked body, or a symbol's bound.
    pub fn held(self) -> Option<TmId> {
        match self {
            DefBody::Checked(t) | DefBody::Symbol(t) => Some(t),
            DefBody::Assumed | DefBody::Sealed | DefBody::Withheld => None,
        }
    }
    pub fn is_assumed(self) -> bool {
        matches!(self, DefBody::Assumed)
    }
}

/// What a session admitted other than by its kernel's check of a body against a type
/// ([`Globals::trust_report`]): names, by door.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TrustReport {
    /// Definitions with NO body, admitted by their type alone: assumptions. (One installed on trust,
    /// its type unchecked, is in `on_trust` too.) Also those in view that owe their bodies.
    pub assumed: Vec<Arc<str>>,
    /// Definitions, data declarations (by their first sort) and records installed WITHOUT a check
    /// ([`Worker::admit_trusted`]).
    pub on_trust: Vec<Arc<str>>,
    /// Definitions whose body has not come ([`DefBody::Withheld`]). Of one that is in `on_trust`, what the body rests on is in `assumed` by the word of whoever withheld it.
    pub withheld: Vec<Arc<str>>,
    /// The native extensions enabled in the session.
    pub native_extensions: Vec<&'static str>,
    /// The definitions that take an extension's answer on literal arguments
    /// ([`Globals::bind_native_op`]), in binding order.
    pub native_operations: Vec<Arc<str>>,
    /// The admitted items in whose OWN check an extension's code answered
    /// (`trace::ReadKind::Answer`): definitions, then data declarations (by their first sort), then
    /// records, each in admission order. Not listed: an item that only mentions one of these, and
    /// an item installed on trust, which had no check here (see `on_trust`).
    pub native_answers: Vec<NativeAnswers>,
    /// The type of the kernel behind the session ([`Globals::before`]), with the compiler's name for it.
    pub decided_by: Option<(std::any::TypeId, &'static str)>,
}

/// What an extension's code answered in one item's check ([`TrustReport::native_answers`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeAnswers {
    pub item: Arc<str>,
    /// the bound operations for which `reduce`'s answer was taken in place of the body
    pub operations: Vec<Arc<str>>,
    /// the data declarations (by their first sort) of which the check met a literal: one written
    /// in the item's terms, evaluated, opened by `peel` or closed by `construct`
    pub literals: Vec<Arc<str>>,
}

impl TrustReport {
    /// [`TrustReport::is_clean_under`] no kernel at all: true only of a session that holds nothing but what is built in.
    pub fn is_clean(&self) -> bool {
        self.is_clean_under::<Globals>()
    }

    /// For a caller who takes the word of a `K`: nothing was assumed or taken on trust, and no native code runs.
    pub fn is_clean_under<K: 'static>(&self) -> bool {
        (self.decided_by).is_none_or(|it| it.0 == std::any::TypeId::of::<K>())
            && self.assumed.is_empty()
            && self.on_trust.is_empty()
            && self.native_extensions.is_empty()
    }
}

/// A closed judgment: what [`Globals::judge`] is asked, and what a [`Judged`] says. Its terms are
/// handles into one session's arena. They may mention that session's admitted items and the
/// question's level parameters, and no variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Statement {
    /// `tm : ty`, and `ty` is a type or a pretype.
    Holds { ty: TmId, tm: TmId },
    /// `a ≡ b : ty`, and both are of the type `ty`.
    Equal { ty: TmId, a: TmId, b: TmId },
    /// `a ≡ b`, and both are types or pretypes.
    EqualTypes { a: TmId, b: TmId },
}

/// The kernel's yes to a [`Statement`], worth what an admission into the same session is worth.
///
/// Only [`Globals::judge`] and [`Globals::judge_with`] make one: the fields are private. So code that must have
/// the kernel's word asks for a `Judged` in its signatures. To write one by hand does not compile:
/// ```compile_fail,E0451
/// # fn f(j: antt_terms::globals::Judged, s: antt_terms::globals::Statement) {
/// let _ = antt_terms::globals::Judged { statement: s, ..j };
/// # }
/// ```
///
/// It rests on what an admission rests on: the kernel behind the session; the session's assumed definitions, items
/// installed on trust and native extensions ([`Globals::trust_report`]); no `unsafe` in the caller.
/// One made inside a group that is then withdrawn ([`Globals::end_group`]), or promised and never installed, is a yes about the
/// session as it stood. If its statement names a withdrawn item, it names nothing any more. If it
/// names none, it holds of what is left, which is all that its check could read.
///
/// It also lists what its task read of admitted items ([`Judged::reads`]), for a front end's cache.
///
/// The statement is handles, and nothing printed from it is the kernel's word. A handle names its
/// term in the session that judged ([`Judged::is_of`]); there it names the same term for as long as
/// the session lives. How that term is printed is up to the session's name writer, which the caller
/// sets ([`Globals::writing_names`]). Compare handles, or print with names of your own keeping.
#[derive(Clone, Debug)]
pub struct Judged {
    session: SessionToken,
    level_params: Arc<[Arc<str>]>,
    statement: Statement,
    reads: Trace,
    /// on a hand that had taken a promise up: a body that it read may yet give way to another
    provisional: bool,
}

impl Judged {
    pub fn statement(&self) -> Statement {
        self.statement
    }
    /// The level parameters that the statement stands under. A term refers to one by its position:
    /// the names are the question's own, for printing.
    pub fn level_params(&self) -> &[Arc<str>] {
        &self.level_params
    }
    /// What the task that judged it read of admitted items, as an admitted item's own trace says what its check read.
    pub fn reads(&self) -> &Trace {
        &self.reads
    }
    /// Whether `g` is the session or hand that judged it, and did so under no promise.
    pub fn is_of(&self, g: &Globals) -> bool {
        !self.provisional && self.session.id() == g.session()
    }
}

/// A session's state: every admitted definition, by `DefId` and by name, and the arena
/// holding their terms (and any candidate terms a client is building).
#[derive(Debug)]
pub struct Globals {
    /// This session's identity token: a heap byte kept for at least the session's whole life,
    /// whose address is the [`SessionId`] — distinct among live sessions by construction, with
    /// no process-wide counter and nothing for the host to supply. Every prepared item, every
    /// load's [`Checking`] and every [`Judged`] holds a share of it ([`SessionToken`]), so the
    /// address is not reissued while one of them lives.
    token: SessionToken,
    terms: Terms,
    /// The session's tables, and what this hand holds in them. A two-phase load's [`Checking`] has a second handle while it is in
    /// flight ([`Globals::load_in_flight`]), and installing an item takes `Arc::get_mut` ([`Globals::own_mut`]),
    /// which is how "a hand installs nothing while a load of its own is being checked" is enforced rather than
    /// promised. (The term arena needs no such discipline: checking tasks only read it, through
    /// snapshots of what was published when the load began.)
    own: Arc<Held>,
    /// Whether this is a [`Globals::hand`].
    is_a_hand: bool,
    /// the promise that this hand has taken up ([`Globals::begin`])
    promise: Option<Promise>,
    /// the id that a hand has set aside for its next data declaration ([`Globals::next_data_id`])
    foretold: Cell<Option<u32>>,
    /// by kind, what [`Globals::reserve`] has given this handle and [`Globals::next_is`] has not taken
    reserved: std::cell::RefCell<[Vec<u32>; 3]>,
    /// [`Globals::next_is`], of a definition and of a record
    chosen: Cell<[Option<u32>; 3]>,
    /// the last list of level names that a definition was prepared with: the next mostly has the same, and shares it
    named_last: std::cell::RefCell<Arc<[Arc<str>]>>,
    /// What the definitions prepared from now on get for their [`Def::unfold_rank`].
    unfold_rank: u128,
    home: u32,
    /// How many items this session has prepared so far: each prepared item carries the count at
    /// its making as its SERIAL, which tells it from every other item this session ever prepared,
    /// whatever their ids. A load's [`Checking`]
    /// keeps the serials of the items it was begun with, and its workers take no other.
    prepared: u64,
    /// `prepared` as of the last time every outstanding id was spent
    /// ([`Globals::abandon_prepared`]): an item with a serial up to this is dead, whatever its id
    /// and bound say. `begin_checking` refuses it. (It does not move while a
    /// load is being checked: `abandon_prepared` refuses then.)
    abandoned: u64,
    /// the serial of the last item that was installed or abandoned
    settled: u64,
    /// How much this hand held when each open group began ([`Globals::begin_group`]), the innermost last.
    groups: Vec<usize>,
    /// The limits of each task ([`Globals::with_limits`]; the default,
    /// [`Globals::on`]'s, is [`Limits::on`]'s).
    task_limits: Limits,
}

/// The session's tables: every admitted definition, data declaration and record, by id and by
/// name, with the built-in prelude's handles: everything a task reads of the session besides the term arena. `Send + Sync` (asserted in `lib.rs`).
#[derive(Debug)]
pub(crate) struct Tables {
    /// `DefId(i)` is row `i`. In this table and the next two a row whose id went to an
    /// item that was refused, abandoned or withdrawn ([`Globals::end_group`]) never settles: an id is issued
    /// once, so a term that was built for such an item never comes to name another.
    pub(crate) defs: Rows<Def>,
    pub(crate) datas: Rows<DataDecl>,
    pub(crate) records: Rows<RecordDecl>,
    /// [`Globals::before`]
    behind: Option<Arc<dyn Behind>>,
    decided_by: Option<(std::any::TypeId, &'static str)>,
    /// (What is written often lies in boxes, off the cache lines that every task reads.)
    named: Box<Shelves>,
    /// the mark that the next holder of rows gets
    marks: Box<AtomicU64>,
    /// The ids that the next PREPARED definition (0), data declaration (1) and record (2) get: drawn before anything is checked, so that a front end can build item i+1's
    /// references while item i waits for its check (`docs/parallelism.md`, stage two, Phase A).
    ids: Box<[AtomicU32; 3]>,
    /// The built-in prelude's handles (`prelude.rs`); `None` only inside [`Globals::try_with_limits`] while
    /// the prelude is being installed.
    pub(crate) prelude: Option<crate::prelude::Prelude>,
    /// The native extensions this session has enabled ([`Globals::with_natives`])
    /// — part of the session's identity: the report
    /// names it and a cache of verdicts must key on it — and the admitted sorts
    /// their scalar literals have been bound to ([`Globals::bind_native_literals`]).
    /// Read by every task on every thread like the
    /// rest of these tables. With no flag the set is empty and nothing is ever bound, and then
    /// no admitted term of the session can hold a literal.
    pub(crate) natives: crate::native::NativeBindings,
    /// [`Globals::writing_names`]
    pub(crate) names: Option<crate::published::NameWriter>,
    /// [`Globals::carrying`]
    pub(crate) carried: Option<Box<crate::published::Carried>>,
}

/// What bears a name (`docs/kernel/signatures.md`, "Names"). Constructors of different declarations may share one
/// (`zero` of ℕ and of Bin): a term addresses a constructor by declaration and index, never
/// by name, and the printer writes `X.c` where the bare name would be ambiguous. All other names are unique.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Named {
    Def(DefId),
    Type(DataName),
    /// in installation order
    Cons(Vec<ConRef>),
}

type Names = BTreeMap<Arc<str>, Named>;

/// Items that lead to no withheld definition. They never will: only a withheld one's mentions change.
type Closed = BTreeSet<ItemRef>;

/// (A power of two, and no more than a `u64` has bits.)
const SHELVES: usize = 16;

/// The session's names, divided by their hashes, so that hands seldom wait for each other.
#[derive(Debug)]
struct Shelves {
    all: [Shelf; SHELVES],
    /// held by whoever gives a body or withdraws
    giving: Mutex<Closed>,
    /// whether something unwound out of a [`Naming`]
    poisoned: AtomicBool,
}

#[derive(Debug, Default)]
#[repr(align(128))]
struct Shelf(RwLock<Names>);

impl Shelves {
    fn of(name: &str) -> usize {
        (FixedState::default().hash_one(name) >> (u64::BITS - SHELVES.ilog2())) as usize
    }

    fn is_poisoned(&self) -> bool {
        self.poisoned.load(Ordering::Relaxed)
    }

    fn read(&self, at: usize) -> RwLockReadGuard<'_, Names> {
        assert!(!self.is_poisoned(), "{POISONED}");
        self.all[at].0.read().expect(POISONED)
    }

    /// The right to give bodies if `gives`, and then the shelves whose bits are set, the lower first. `None`: poisoned.
    fn write(&self, which: u64, gives: bool) -> Option<Naming<'_>> {
        let giving = gives.then(|| self.giving.lock()).transpose().ok()?;
        let these = (0..SHELVES).filter(|at| which >> at & 1 == 1);
        let held: Option<_> = these.map(|at| self.all[at].0.write().ok()).collect();
        let held = (which, held?, giving);
        (!self.is_poisoned()).then(|| Naming(self, held, std::thread::panicking()))
    }
}

/// What [`Shelves::write`] holds, and whether the thread was unwinding by then.
struct Naming<'t>(
    &'t Shelves,
    (
        u64,
        Vec<RwLockWriteGuard<'t, Names>>,
        Option<MutexGuard<'t, Closed>>,
    ),
    bool,
);

impl Naming<'_> {
    /// The shelf of `name`, which is held.
    fn shelf(&mut self, name: &str) -> &mut Names {
        let (which, at) = (self.1.0, Shelves::of(name));
        assert!(which >> at & 1 == 1, "the shelf is held");
        &mut self.1.1[(which & ((1 << at) - 1)).count_ones() as usize]
    }
}

impl Drop for Naming<'_> {
    fn drop(&mut self) {
        if !self.2 && std::thread::panicking() {
            self.0.poisoned.store(true, Ordering::Relaxed);
        }
    }
}

/// Frees `name`, if `item` has it in `names`.
fn forget(names: &mut Names, (name, its): (&str, Named), item: ItemRef) {
    match names.get_mut(name) {
        Some(it) if *it == its => _ = names.remove(name),
        Some(Named::Cons(all)) => all.retain(|c| ItemRef::Data(c.data) != item),
        _ => {}
    }
}

/// What one hand has admitted and not yet published, or what a [`Promise`] has published. What it holds when it is dropped nobody sees again.
#[derive(Debug)]
pub(crate) struct Held {
    pub(crate) tables: Arc<Tables>,
    /// the mark on the rows that are its own
    mark: u64,
    /// in the order in which they were admitted
    order: Vec<ItemRef>,
    /// The names of the definitions that its doors checked. They are claimed as they are published, so two hands may hold one
    /// in passing. All other names are claimed as their items are admitted.
    passing: Names,
    /// promised definitions, with the bodies that it has checked ([`Globals::keep`])
    pub(crate) kept: Vec<(u32, Def)>,
    /// Of a promise: how many bodies have been kept for it, and whether one has had a second. Then it is not installed, so an id names one body.
    bodies: (usize, bool),
    /// [`Globals::hand_apart`]: then all names stay in `passing`
    apart: bool,
}

impl Held {
    fn nothing(tables: &Arc<Tables>) -> Held {
        Held {
            tables: Arc::clone(tables),
            mark: tables.new_mark(),
            order: Vec::new(),
            passing: Names::new(),
            kept: Vec::new(),
            bodies: (0, false),
            apart: false,
        }
    }

    pub(crate) fn named(&self, name: &str) -> Option<Named> {
        let claimed = || self.tables.named(name).get(name).cloned();
        match self.passing.get(name) {
            None => claimed(),
            Some(Named::Cons(own)) if let Some(Named::Cons(all)) = claimed() => {
                Some(Named::Cons([&all[..], own].concat()))
            }
            own => own.cloned(),
        }
    }

    fn withdraw_from(&mut self, since: usize) {
        let t = &self.tables;
        // (`Drop` comes here: on a poisoned lock nothing is withdrawn and nothing panics)
        let all = || t.named.write(t.shelves_of(&self.order[since..]), true);
        let Some(Some(mut named)) = (since < self.order.len()).then(all) else {
            return;
        };
        for item in self.order.drain(since..).rev() {
            if (self.kept.pop_if(|it| ItemRef::Def(DefId(it.0)) == item)).is_some() {
                continue;
            }
            // (the rows of a promise stay for the hands that have read them)
            let (mark, order) = (t.mark(item).expect("written"), Ordering::Relaxed);
            _ = mark.compare_exchange(self.mark, NOBODY, order, order);
            t.names_of(item, |x, its| forget(&mut self.passing, (x, its), item));
            t.forget(&mut named, item);
        }
    }

    /// Puts what is held under the mark `to`, each item after what it mentions, and with it the rows of the promise that it keeps. A body
    /// that was kept goes to the definition that owes it. Refused if another hand has taken one of the names.
    fn publish(&mut self, to: u64, promised: &[ItemRef]) -> Result<(), Error> {
        let t = &self.tables;
        // (all its names, so that whoever has found one finds the others)
        let shelves = t.shelves_of(&self.order) | t.shelves_of(promised);
        let mut named = t.naming(shelves, !promised.is_empty());
        if let Some(taken) = (self.passing.keys()).find(|x| named.shelf(x).contains_key(*x)) {
            return Err(duplicate_error(taken, "what another hand has admitted"));
        }
        for (x, it) in std::mem::take(&mut self.passing) {
            named.shelf(&x).insert(x, it);
        }
        let mark = |it: &ItemRef| t.mark(*it).expect("written").store(to, Ordering::Release);
        let (mut promised, mut kept) = (promised.iter().peekable(), self.kept.drain(..));
        for item in &self.order {
            std::iter::from_fn(|| promised.next_if(|it| !t.owed(it))).for_each(mark);
            if promised.next_if_eq(&item).is_some() {
                let (id, def) = kept.next().expect("kept");
                t.defs.get(id).expect("promised").give(def);
            }
            mark(item);
        }
        promised.for_each(mark);
        Ok(())
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        self.withdraw_from(0);
    }
}

/// Definitions that are published, some of them with their bodies owing ([`Globals::promise`]). Dropped, it is withdrawn: its names come free, and its rows never settle.
#[derive(Debug)]
pub struct Promise(Held);

/// What a hand has made of a promise ([`Globals::done`]).
#[derive(Debug)]
pub struct Kept(Promise, Held);

impl Kept {
    /// Drops what the hand made.
    pub fn into_promise(self) -> Promise {
        self.0
    }

    /// What was promised, and what was admitted for it, stand from now on like anything that a door admits; unless some of it mentions or has read what has
    /// not settled, a body was kept twice, or another hand has taken one of its names: then the promise comes back. It gives what was admitted, in order.
    pub fn install(self) -> Result<Vec<ItemRef>, Promise> {
        let Kept(mut promise, mut made) = self;
        let sees = Sees {
            own: made.mark,
            also: PROMISED,
            nodes: u32::MAX,
        };
        let defs = Table(&made.tables.defs, &made.kept, sees, u32::MAX);
        let stands = |it: &ItemRef| {
            let mark = (made.tables.mark(*it)).map(|it| it.load(Ordering::Acquire));
            mark == Some(SETTLED) || mark == Some(made.mark) || promise.0.order.contains(it)
        };
        let may = made.order.iter().all(|it| match *it {
            ItemRef::Def(d) => {
                let def = held(defs, d.0);
                def.mentions.iter().all(stands) && def.trace.reads.iter().all(|r| stands(&r.item()))
            }
            _ => false,
        });
        if !may || promise.0.bodies.1 || made.publish(SETTLED, &promise.0.order).is_err() {
            return Err(promise);
        }
        promise.0.order.clear();
        Ok(std::mem::take(&mut made.order))
    }
}

/// What a data-declared TYPE name denotes: a sort of a data declaration, or a record. (A
/// constructor name may denote several constructors: [`Globals::cons_named`].)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataName {
    Sort(SortRef),
    Record(RecordId),
}

impl Named {
    /// In words, for the duplicate error.
    #[cold]
    fn describe(self, items: Items<'_>) -> Option<String> {
        Some(match self {
            Named::Def(_) => "a definition".into(),
            Named::Type(DataName::Sort(_)) => "a data type".into(),
            Named::Type(DataName::Record(_)) => "a record".into(),
            // by the declaration's first sort, as the board (which knows no more) says it too
            Named::Cons(all) => {
                let of = items.name_of(ItemRef::Data(all.first()?.data))?;
                format!("a constructor of `{of}`")
            }
        })
    }
}

/// Whether `def` came in by its checked type, and its body is still to come.
fn owes(def: &Def) -> bool {
    def.body == DefBody::Withheld && !def.admission.is_trusted()
}

const POISONED: &str = "a panic left this session's tables half changed, so it admits nothing more: report the first panic";

impl Tables {
    /// The names among which `name` would be.
    pub(crate) fn named(&self, name: &str) -> RwLockReadGuard<'_, Names> {
        self.named.read(Shelves::of(name))
    }

    fn naming(&self, shelves: u64, gives: bool) -> Naming<'_> {
        self.named.write(shelves, gives).expect(POISONED)
    }

    /// A bit for each shelf on which a name of `items` lies.
    fn shelves_of(&self, items: &[ItemRef]) -> u64 {
        let mut all = 0;
        for item in items {
            self.names_of(*item, |x, _| all |= 1 << Shelves::of(x));
        }
        all
    }

    fn new_mark(&self) -> u64 {
        self.marks.fetch_add(1, Ordering::Relaxed)
    }

    /// Of `item`'s row, if that is written.
    fn mark(&self, item: ItemRef) -> Option<&AtomicU64> {
        Some(match item {
            ItemRef::Def(d) => &self.defs.get(d.0)?.mark,
            ItemRef::Data(x) => &self.datas.get(x.0)?.mark,
            ItemRef::Record(r) => &self.records.get(r.0)?.mark,
        })
    }

    /// Whether `item` was admitted with its body owing.
    fn owed(&self, item: &ItemRef) -> bool {
        matches!(item, ItemRef::Def(d) if self.defs.get(d.0).is_some_and(|row| owes(&row.item)))
    }

    /// The names of `item`, whose row is written.
    fn names_of(&self, item: ItemRef, mut each: impl FnMut(&Arc<str>, Named)) {
        match item {
            ItemRef::Def(d) => {
                let def = &self.defs.get(d.0).expect("written").item;
                each(&def.name, Named::Def(d));
            }
            ItemRef::Record(r) => {
                let decl = &self.records.get(r.0).expect("written").item;
                each(&decl.name, Named::Type(DataName::Record(r)));
            }
            ItemRef::Data(data) => {
                let decl = &self.datas.get(data.0).expect("written").item;
                for (it, sort) in decl.sorts.iter().zip(0..) {
                    let sort = DataName::Sort(SortRef { data, sort });
                    each(&it.name, Named::Type(sort));
                }
                for (it, con) in decl.cons.iter().zip(0..) {
                    each(&it.name, Named::Cons(vec![ConRef { data, con }]));
                }
            }
        }
    }

    /// All of `item`'s names, or none if another hand has come first.
    fn claim(&self, item: ItemRef) -> Result<(), Error> {
        let (mut named, mut taken) = (self.naming(self.shelves_of(&[item]), false), None);
        self.names_of(item, |x, new| match named.shelf(x).entry(x.clone()) {
            Entry::Vacant(free) => _ = free.insert(new),
            Entry::Occupied(old) => match (old.into_mut(), new) {
                (Named::Cons(all), Named::Cons(new)) => all.extend(new),
                _ => taken = Some(duplicate_error(x, "what another hand has admitted")),
            },
        });
        taken
            .inspect(|_| self.forget(&mut named, item))
            .map_or(Ok(()), Err)
    }

    /// Frees the names that `item` has in `named`.
    fn forget(&self, named: &mut Naming<'_>, item: ItemRef) {
        self.names_of(item, |x, its| forget(named.shelf(x), (x, its), item));
    }
}

/// Row `id`, which the caller knows to hold an item: it has the id from a name table, a native
/// binding or a published item.
fn held<T>(rows: Table<'_, T>, id: u32) -> &T {
    rows.get(id as usize).unwrap_or_else(|| {
        panic!("no item is held under id #{id}: its item was refused, abandoned or withdrawn")
    })
}

/// What a prepared item of any kind carries ([`Globals::header`]).
#[derive(Debug)]
struct Header {
    /// A share of the preparing session's token: the item's terms are indices into THAT session's
    /// arena, and a load of any other session refuses it.
    session: SessionToken,
    /// Which of its session's prepared items this is ([`Globals::prepared`]'s count at its making).
    serial: u64,
    /// The items before this one in file order: what its check may refer to (`published.rs`).
    bound: Bound,
    mentions: Vec<ItemRef>,
}

/// A definition whose terms are built, whose block is closed and whose id is fixed,
/// not yet checked: the first half of [`Globals::add_definition`] (`docs/parallelism.md`, stage
/// two, Phase A). Only [`Globals::prepare_definition`] and the four calls like it
/// hand one out, so its id and block are the session's own; a load ([`Globals::begin_checking`]) checks
/// and installs it.
#[derive(Debug)]
pub struct PreparedDef {
    header: Header,
    id: DefId,
    /// True for a definition that a one-shot door made without a body. A check may find a withheld body only then.
    owing: bool,
    name: Arc<str>,
    level_names: Arc<[Arc<str>]>,
    ty: TmId,
    body: DefBody,
    block: Block,
    unfold_rank: u128,
    home: u32,
}

/// A data declaration whose signature terms are built, whose shape has been looked at and — if
/// the shape and the session's limits allow it — whose sorts, constructors and eliminators are
/// already DERIVED and frozen into its block, not yet checked (Phase A). One that met a limit
/// carries the refusal, which submitting it reports. Only [`Globals::prepare_data`] makes one.
#[derive(Debug)]
pub struct PreparedData {
    header: Header,
    id: DataId,
    sig: DataSig,
    /// The derived declaration, or why there is none.
    derived: Result<DataDecl, NotDerived>,
}

/// A record declaration derived and frozen into its block, not yet checked (Phase A). Only
/// [`Globals::prepare_record`] makes one.
#[derive(Debug)]
pub struct PreparedRecord {
    header: Header,
    decl: RecordDecl,
}

/// An admitted (or prepared) item by its position in this session's tables: what a prepared
/// item's terms MENTION — its static dependencies, a superset of the items its check can read
/// (`docs/parallelism.md`, stage two: an item is ready to check when everything it mentions is
/// published).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ItemRef {
    Def(DefId),
    Data(DataId),
    Record(RecordId),
}

/// One prepared item of any kind: what a two-phase driver holds between preparing a file and
/// having it checked ([`Worker::check`]).
#[derive(Debug)]
pub enum PreparedItem {
    Def(PreparedDef),
    Data(PreparedData),
    Record(PreparedRecord),
}

impl PreparedItem {
    /// The item's id.
    pub fn item(&self) -> ItemRef {
        match self {
            PreparedItem::Def(p) => ItemRef::Def(p.id),
            PreparedItem::Data(p) => ItemRef::Data(p.id),
            PreparedItem::Record(p) => ItemRef::Record(p.decl.id),
        }
    }

    fn header(&self) -> &Header {
        match self {
            PreparedItem::Def(p) => &p.header,
            PreparedItem::Data(p) => &p.header,
            PreparedItem::Record(p) => &p.header,
        }
    }

    /// Every other item its terms mention — what must be published before it can be checked.
    pub fn mentions(&self) -> &[ItemRef] {
        &self.header().mentions
    }

    /// The definition, sort and record names it declares — those that must be unique among all
    /// names —, in the order the front doors consider them.
    pub fn names(&self) -> Vec<&str> {
        match self {
            PreparedItem::Def(p) => vec![&p.name],
            PreparedItem::Data(p) => p.sig.sorts.iter().map(|x| x.name.as_str()).collect(),
            PreparedItem::Record(p) => vec![&p.decl.name],
        }
    }

    /// The constructor names it declares (none but for a data declaration).
    pub(crate) fn con_names(&self) -> Vec<&str> {
        match self {
            PreparedItem::Data(p) => p.sig.cons.iter().map(|c| c.name.as_str()).collect(),
            PreparedItem::Def(_) | PreparedItem::Record(_) => Vec::new(),
        }
    }

    /// The item's names are free (`docs/kernel/signatures.md`, "Names"; `DataSig::first_unavailable_name` states the rule for a data
    /// declaration): none is taken in what `own` sees named, and, in a load, none is declared by an EARLIER item of `board`, which knows
    /// what every item declares, whatever order they are checked in. `items` is read for the refusal's words alone.
    fn names_free(&self, own: &Held, board: Option<&Board>, items: Items<'_>) -> Result<(), Error> {
        let bound = self.header().bound;
        let earlier_type_or_def = |n: &str| {
            (board.and_then(|b| b.first_declarer(n))).is_some_and(|by| bound.includes(by))
        };
        let taken_for_con = |n: &str| {
            matches!(own.named(n), Some(Named::Def(_) | Named::Type(_))) || earlier_type_or_def(n)
        };
        let taken = |n: &str| {
            own.named(n).is_some()
                || earlier_type_or_def(n)
                || board.is_some_and(|b| b.con_declared_before(n, bound, None))
        };
        // the same words whether the holder is installed or an earlier item of the load
        let describe = |n: &str| {
            let held = (own.named(n).and_then(|it| it.describe(items.lent())))
                .or_else(|| board?.describe_holder(n, bound));
            duplicate_error(n, held.as_deref().unwrap_or("an earlier declaration"))
        };
        let refused = match self {
            PreparedItem::Def(p) => taken(&p.name).then(|| describe(&p.name)),
            PreparedItem::Record(p) => taken(&p.decl.name).then(|| describe(&p.decl.name)),
            PreparedItem::Data(p) => p
                .sig
                .first_unavailable_name(taken, taken_for_con)
                .map(|clash| DataSig::name_error(clash, describe)),
        };
        refused.map_or(Ok(()), Err)
    }

    /// Puts the item, over `view`, to the kernel behind, and writes its row under `mark` if it passes. A one-shot door and a
    /// load's [`Worker::check`] both come here: no other code makes a row for a checked item. ([`Globals::keep`] adds a body to a row that is already there.)
    fn check_into(
        self,
        view: View<'_>,
        limits: Limits,
        mark: u64,
        cost: &mut TaskCost,
    ) -> Result<(), Error> {
        let t = view.items.tables;
        match self {
            PreparedItem::Def(p) => {
                t.defs
                    .set(p.id.0, p.admitted(view, limits, cost, false)?, mark)
            }
            PreparedItem::Data(p) => {
                let fault = |decl| {
                    let of = (p.id, &p.sig, decl);
                    walked(view, limits, |st| {
                        crate::data::in_shape(view, st, of, &limits)
                    })
                };
                // (the kernel is not to hold what cannot be kept here)
                let mut decl = p
                    .derived
                    .map_err(|no| fault(None).map_or_else(|| no.into_error(), Error::for_now))?;
                #[cfg(debug_assertions)]
                if let Some(bug) = walked(view, limits, |st| {
                    let own = view.with_own_data(&decl);
                    crate::data::as_stated::check_transcription(own, st, p.id, &p.sig)
                }) {
                    return Err(bug);
                }
                let said = behind(view, limits, cost, Asked::Data(p.id, &p.sig));
                let reads = said.map_err(|no| no.or_for_now(|| fault(Some(&decl))))?;
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                t.datas.set(decl.id.0, decl, mark);
            }
            PreparedItem::Record(p) => {
                let fault = || {
                    walked(view, limits, |st| {
                        crate::record::in_shape(view, st, &p.decl)
                    })
                };
                let said = behind(view, limits, cost, Asked::Record(&p.decl));
                let reads = said.map_err(|no| no.or_for_now(fault))?;
                let mut decl = p.decl;
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                t.records.set(decl.id.0, decl, mark);
            }
        }
        Ok(())
    }
}

/// The reads on which the kernel's yes to `asked` rests, or as `Err` those on which it rests that two sides differ.
fn behind(
    view: View<'_>,
    limits: Limits,
    cost: &mut TaskCost,
    asked: Asked<'_>,
) -> Result<Result<Trace, Trace>, Error> {
    let Some(kernel) = &view.items.tables.behind else {
        let why = "this session has no kernel, so it can check nothing: open it by `antt_elab::session::kernel::core_session`, or put a kernel behind it by `Globals::before`";
        return Err(Error::new(ErrorKind::NotYetSupported, why));
    };
    limits.stack.check_thread();
    let answer = kernel.ask(view.showing(limits.stack), limits, asked);
    let reads = (answer.reads.iter()).map(|&(item, kind)| crate::trace::Read::of(item, kind));
    let reads = Trace {
        reads: reads.collect(),
    };
    *cost = answer.cost;
    match answer.said {
        Said::Yes => Ok(Ok(reads)),
        Said::Differ => Ok(Err(reads)),
        Said::Limit(limit) => Err(limit_error(limit).having_read(reads)),
        Said::No(kind) => {
            let named = ErrorKind::named(&kind).unwrap_or(ErrorKind::Internal);
            let found = out_of_scope(view, limits, asked);
            let plain = || match named {
                ErrorKind::Internal => {
                    let why = format!("bug in antt: the kernel says {kind:?}; please report it");
                    Error::new(named, why).for_now()
                }
                _ => Error::new(named, format!("the kernel refuses this ({kind})")).for_now(),
            };
            Err(found.unwrap_or_else(plain).having_read(reads))
        }
    }
}

/// What a walk for the words of a refusal finds.
fn walked(
    view: View<'_>,
    limits: Limits,
    walk: impl for<'v> FnOnce(&mut Store<'v>) -> Result<(), Error>,
) -> Option<Error> {
    let ended = Store::run(for_a_walk(limits), |st| {
        st.task = TaskState::new(view.token.id());
        st.task.keep_no_trace();
        st.met.begin(Block { start: 0, end: 0 });
        walk(st)
    });
    ended.ok()?.err().filter(|it| it.limit.is_none())
}

/// Of a definition or a judgment.
fn out_of_scope(view: View<'_>, limits: Limits, asked: Asked<'_>) -> Option<Error> {
    let held = |tm: Option<TmId>| tm.map_or(DefBody::Assumed, DefBody::Checked);
    let (name, levels, all) = match asked {
        Asked::Def {
            name,
            levels,
            ty,
            body,
            ..
        } => (name, levels, vec![(ty, body)]),
        Asked::Keep(d, levels, ty, tm) => {
            // (it is hidden from its own body)
            let name = &view.items.tables.defs.get(d.0)?.item.name;
            (&**name, levels, vec![(ty, held(tm))])
        }
        Asked::Pay(d, levels, ty, tm) => {
            let name = view.items.name_of(ItemRef::Def(d))?;
            (&**name, levels, vec![(ty, DefBody::Checked(tm))])
        }
        Asked::Judge(_, levels, statement) => {
            let all = match statement {
                Statement::Holds { ty, tm } => vec![(ty, Some(tm))],
                Statement::Equal { ty, a, b } => vec![(ty, Some(a)), (ty, Some(b))],
                Statement::EqualTypes { a, b } => vec![(a, None), (b, None)],
            };
            let all = all.into_iter().map(|(ty, tm)| (ty, held(tm)));
            ("a judgment", levels, all.collect())
        }
        Asked::Data(..) | Asked::Record(_) | Asked::Written(_) => return None,
    };
    let levels = levels.len() as u32;
    walked(view, limits, |st| {
        (all.into_iter()).try_for_each(|(ty, body)| in_scope(view, st, name, levels, ty, body))
    })
}

/// The walk of a definition's type and of what it holds.
fn in_scope<'v>(
    view: View<'_>,
    st: &mut Store<'v>,
    name: &str,
    levels: u32,
    ty: TmId,
    body: DefBody,
) -> Result<(), Error> {
    let ev = view.ev_in(st);
    let (of_type, of_held) = places(body);
    let closed = Vars { all: 0, dims: 0 };
    crate::scope::scope_ok_at(&ev, st, ty, of_type, closed, levels)
        .map_err(|e| in_def(name, "type", e))?;
    if let Some(held) = body.held() {
        crate::scope::scope_ok_at(&ev, st, held, of_held, closed, levels)
            .map_err(|e| in_def(name, "body", e))?;
    }
    seal_ok(view.terms, ty, body).map_err(|e| in_def(name, "type", e))
}

/// Phase B of a two-phase load, begun by [`Globals::begin_checking`]: a second handle on the
/// session's tables, a handle on its shared term arena (everything prepared is published in it),
/// and a board that lists the prepared items — everything a [`Worker`] reads,
/// OWNED, so that it is `Send + Sync + 'static` and a driver may hand it (in an `Arc`) to threads
/// that outlive the load, taking it back when they are done with it. While it exists the
/// handle that began it installs nothing; its arena can be written (the checking tasks' snapshots cover what was prepared);
/// [`Globals::finish_checking`] consumes it and installs what was checked.
#[derive(Debug)]
pub struct Checking {
    /// what the session's [`Globals::load_in_flight`] counts
    own: Arc<Held>,
    shared: Arc<crate::syntax::SharedTerms>,
    board: Board,
    /// A share of the session's token, so that its id stays this session's alone while the
    /// load is in flight (a `Checking` is owned: it can outlive its `Globals`).
    token: SessionToken,
    limits: Limits,
}

impl Checking {
    pub fn board(&self) -> &Board {
        &self.board
    }

    /// A [`Worker`] for this load on the CURRENT thread, whose stack budget is `stack`
    /// ([`StackBudget::at_thread_entry`], taken by the thread itself; [`StackBudget::UNLIMITED`] for no probe).
    /// Making one takes the shared tables' reader handles once; checking with it then writes one shared
    /// reference count per item and no other — the item's own share of the session's token, given
    /// back when the check consumes it. Must
    /// not panic (the pool's threads make theirs outside the `catch_unwind` that turns a check's panic into the item's fate, with
    /// an item already in hand) — and cannot, for any arena whose ids fit `u32`, which is all of them.
    pub fn worker(&self, stack: StackBudget) -> Worker<'_> {
        let sees = Sees {
            own: self.own.mark,
            also: self.board.mark,
            nodes: self.shared.len() as u32,
        };
        Worker {
            load: self,
            sees,
            limits: self.limits.with_stack(stack),
            terms: Terms::over(&self.shared),
            last: None,
        }
    }
}

/// One thread's means of checking the items of a load. It never waits for an item or for another task's work. Each
/// [`Worker::check`] is one task; on success the item's row is written under the
/// board's mark, where later tasks read it. The caller (the driver's scheduler) promises that everything an item mentions is
/// published before its check starts.
///
/// Its task arena is emptied before each item ([`Terms::reset`]) rather than built and dropped per item.
/// The point is not the allocation: an arena per item clones and drops the shared tables'
/// `Arc`s — reference counts that every thread's readers also point at — so each such write
/// invalidates a cache line other threads are reading (`docs/parallelism.md`, stage two, landed,
/// has the measurement).
pub struct Worker<'g> {
    load: &'g Checking,
    /// the nodes are counted before `terms` takes its first snapshot
    sees: Sees,
    limits: Limits,
    terms: Terms,
    /// what the item checked last might see ([`Worker::last_check`])
    last: Option<Bound>,
}

/// What checking one item came to ([`Worker::check`]).
#[derive(Debug)]
pub struct CheckOutcome {
    /// Admitted (and published into the board), or why not. `Ok` speaks of this item given the
    /// load's earlier ones, assumptions among them, and installs nothing:
    /// [`Globals::finish_checking`] installs the items up to the first not admitted, and only what
    /// is installed is the session's and in its [`Globals::trust_report`].
    pub verdict: Result<(), Error>,
    /// What the check's task took.
    pub cost: TaskCost,
}

/// What one task took. Of a check, the kernel behind reports it ([`crate::behind::Answer::cost`]). The parallel checker
/// gives it per item ([`CheckOutcome`]); the one-shot doors and [`Globals::in_task`] through their `_with_cost` forms.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TaskCost {
    /// Steps taken: all of them if the task finished, the count at the refusal if it was refused past a limit.
    pub steps: u64,
    /// Rows of toil taken: the work that steps do not count ([`crate::store::Resource::Toil`]). `None` where it is not
    /// known: a refusal past another limit carries its steps and not its toil.
    pub toil: Option<u64>,
    /// The most bytes that the task's values took.
    pub peak_store_bytes: u64,
    /// The most that the task's memory limit was held against.
    pub peak_charged_bytes: u64,
    /// Where the task's bytes went, by table, if that was reported.
    pub store_census: Vec<crate::store::TableCensus>,
}

impl Worker<'_> {
    /// Check one prepared item and, if it is admitted, publish it into the board. The verdict
    /// is the one the one-shot door gives. The terms that a refusal names or shows ([`Error::parts`]) may be handles of this
    /// worker's arena, which it lends until its next call ([`Worker::last_check`]).
    ///
    /// # Panics
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// one of the items the load was begun with.
    pub fn check(&mut self, item: PreparedItem) -> CheckOutcome {
        // (a scratch handle is never issued twice, so one that crossed items or tasks names nothing
        // and is refused in words, in every build)
        self.terms.reset();
        self.last = Some(item.header().bound);
        self.refuse_foreign("Worker::check", &item);
        let (mut cost, board) = (TaskCost::default(), &self.load.board);
        let view = self.view(item.header().bound);
        let verdict = (item.names_free(&self.load.own, Some(board), view.items))
            .and_then(|()| item.check_into(view, self.limits, board.mark, &mut cost));
        CheckOutcome { verdict, cost }
    }

    /// What it takes to print what a refusal of this worker's last [`Worker::check`] shows. `None` before the first
    /// check, and once the worker has gone on to [`Worker::admit_trusted`], which empties the arena too.
    pub fn last_check(&self) -> Option<Showing<'_>> {
        Some(self.view(self.last?).showing(self.limits.stack))
    }

    /// Refuses another session's item (the load's [`Checking`] keeps the session's identity its alone), and an item of this
    /// session that the load was not begun with; both in every build.
    fn refuse_foreign(&self, door: &str, item: &PreparedItem) {
        assert!(
            item.header().session.id() == self.load.token.id(),
            "{door}: the prepared item `{}` was prepared by ANOTHER SESSION (another `Globals`) \
             — a prepared item's terms are indices into the arena of the session that prepared it \
             and mean nothing in this one; check it with a `Worker` of the session \
             whose `prepare_…` made it",
            item.names().first().copied().unwrap_or("?")
        );
        assert!(
            (self.load.board.expected)
                .binary_search(&(item.item(), item.header().serial))
                .is_ok(),
            "{door}: the prepared item `{}` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS \
             BEGUN WITH (it was left out of the list given to `begin_checking`, prepared after it, or \
             kept after its id was spent) — a load checks exactly the items handed to `begin_checking`; prepare it \
             again and hand it to the load it belongs to",
            item.names().first().copied().unwrap_or("?")
        );
    }

    /// Admit one prepared item WITHOUT CHECKING IT and publish it into the board, where later
    /// items read it exactly as if [`Worker::check`] had admitted it (`crate::trust` says what
    /// this is for and why it asks for a grant). What this door guarantees of it: the item was
    /// prepared by this session, so its terms are final and a data
    /// declaration's are derived from its signature's shape (one whose shape allows no derivation
    /// is refused); its names are free (refused otherwise, with the words `check` uses); its
    /// own terms pass the scope pass (bound indices, known items at their level arity,
    /// levels in scope, no metavariable — refused otherwise, in a check's words);
    /// it records [`Admission::Trusted`] and an
    /// empty trace. What the CALLER answers for, as for `check`: everything it mentions is
    /// published; and — for this door only — that something else has TYPED the terms, because
    /// nothing here does: not the type's sort, not the body against it, not the signature or
    /// boundary checks ([`Admission::Trusted`] says what then rests on it).
    ///
    /// # Panics
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// one of the items the load was begun with.
    pub fn admit_trusted(&mut self, _: TrustedAdmission, item: PreparedItem) -> Result<(), Error> {
        self.terms.reset();
        self.last = None;
        self.refuse_foreign("Worker::admit_trusted", &item);
        let (view, board) = (self.view(item.header().bound), &self.load.board);
        item.names_free(&self.load.own, Some(board), view.items)?;
        let t = view.items.tables;
        // the scope pass runs in a task of its own (it reads other items' interfaces and counts a
        // step per node); what that task took is not reported, and what it read is not recorded
        match item {
            PreparedItem::Def(p) => {
                let (id, name) = (p.id, p.name.clone());
                let def = self
                    .run_scope_task(|st| p.admit_trusted(view, st))
                    .unwrap_or_else(|limit| {
                        Err(in_def(&name, "scope check", limit_error(limit)))
                    })?;
                t.defs.set(id.0, def, board.mark);
            }
            PreparedItem::Data(p) => {
                (t.behind.iter()).for_each(|it| it.trusts(p.id, &p.sig));
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let decl = decl.map_err(limit_error)??;
                t.datas.set(decl.id.0, decl, board.mark);
            }
            PreparedItem::Record(p) => {
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let decl = decl.map_err(limit_error)??;
                t.records.set(decl.id.0, decl, board.mark);
            }
        }
        Ok(())
    }

    /// What an item prepared against `bound` may see: the session's tables and the board's
    /// earlier items, through this worker's arena.
    fn view(&self, bound: Bound) -> View<'_> {
        let Checking { own, board, .. } = self.load;
        View {
            terms: &self.terms,
            items: Items::of_tables(own, self.sees, bound, &[]).on_board(board),
            token: &self.load.token,
        }
    }

    /// A task for the scope pass of an item that is taken on trust ([`for_a_walk`]). It records no
    /// reads, so its trace must not be taken, and it reports no cost.
    fn run_scope_task<R>(
        &self,
        f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
    ) -> Result<R, ResourceLimitExceeded> {
        let mut task = TaskState::new(self.load.token.id());
        task.keep_no_trace();
        Store::run(for_a_walk(self.limits), |st| {
            st.task = task;
            f(st)
        })
    }
}

/// For the scope pass on trust, which takes a step a node: what passed a check under a low step limit is not refused for its size.
fn for_a_walk(limits: Limits) -> Limits {
    limits.with_max_steps(limits.max_steps.max(Limits::DEFAULT_MAX_STEPS))
}

/// A task under `limits`, for the duration of `f`. `Err`: it was refused past a limit, and its reads are in the error. Either way what it
/// took is in `cost`.
fn run_task_in<R>(
    limits: Limits,
    task: TaskState,
    cost: &mut TaskCost,
    f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
) -> Result<R, Error> {
    let mut reads = Trace::default();
    let r = Store::run(limits, |st| {
        st.task = task;
        // (only the trace is touched after a limit, which is then raised again)
        let r = crate::store::catch_resource_limit(|| f(st)).unwrap_or_else(|limit| {
            reads = st.task.what_was_read();
            resume_unwind(Box::new(limit))
        });
        (r, st.steps(), st.held())
    });
    match r {
        Ok((r, steps, peak_charged_bytes)) => {
            *cost = TaskCost {
                steps,
                toil: Some(0),
                peak_charged_bytes,
                ..TaskCost::default()
            };
            Ok(r)
        }
        Err(limit) => {
            *cost = TaskCost {
                steps: limit.steps,
                toil: (limit.resource == crate::store::Resource::Toil).then_some(limit.limit),
                peak_store_bytes: limit.bytes,
                peak_charged_bytes: limit.bytes,
                store_census: Vec::new(),
            };
            Err(limit_error(limit).having_read(reads))
        }
    }
}

impl PreparedDef {
    pub fn id(&self) -> DefId {
        self.id
    }
    pub fn block(&self) -> Block {
        self.block
    }
    /// Every other item this definition's terms mention, each once, in id order.
    pub fn mentions(&self) -> &[ItemRef] {
        &self.header.mentions
    }
}

impl PreparedData {
    pub fn id(&self) -> DataId {
        self.id
    }
    /// The signature this declaration was prepared from.
    pub fn sig(&self) -> &DataSig {
        &self.sig
    }
    /// Whether the signature's shape and the session's limits allowed deriving (see
    /// [`PreparedData`]).
    pub fn derived(&self) -> bool {
        self.derived.is_ok()
    }
}

impl PreparedRecord {
    pub fn id(&self) -> RecordId {
        self.decl.id
    }
}

impl PreparedDef {
    /// The record to publish, if the kernel takes it. `keeps`: it is the body that its id owes.
    fn admitted(
        self,
        view: View<'_>,
        limits: Limits,
        cost: &mut TaskCost,
        keeps: bool,
    ) -> Result<Def, Error> {
        assert!(
            self.body != DefBody::Withheld || self.owing,
            "`{}` has its body withheld: it comes in on trust alone (Worker::admit_trusted)",
            self.name
        );
        // (the type of a definition that owes its body names only what stands)
        let mut named = (self.header.mentions.iter()).filter(|_| self.body == DefBody::Withheld);
        if let Some(it) = named.find(|it| view.items.name_of(**it).is_none()) {
            let why = Error::new(
                ErrorKind::UnknownDefinition,
                format!("{it:?} does not exist"),
            );
            return Err(in_def(&self.name, "type or body", why));
        }
        let asked = match keeps {
            true => Asked::Keep(self.id, &self.level_names, self.ty, self.body.held()),
            false => Asked::Def {
                id: self.id,
                name: &self.name,
                levels: &self.level_names,
                ty: self.ty,
                body: self.body,
                rank: self.unfold_rank,
                mentions: &self.header.mentions,
            },
        };
        let stopped = |e: Error| match e.parts() {
            &[crate::error::Part::Limit(met)] => {
                let kernel = view.items.tables.behind.as_ref();
                let more = kernel.and_then(|it| it.of_its_limit(met));
                in_def(&self.name, "check", e.and(more))
            }
            _ if e.is_unworded() => in_def(&self.name, "check", e),
            _ => e,
        };
        let reads = behind(view, limits, cost, asked).map_err(stopped)?;
        Ok(self.finish(reads.expect("no judgment")))
    }

    /// The record of this definition as admitted with `trace`.
    fn finish(self, trace: Trace) -> Def {
        let level_params =
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
        Def {
            name: self.name,
            level_params,
            level_names: self.level_names,
            ty: self.ty,
            body: self.body,
            block: self.block,
            trace,
            mentions: self.header.mentions,
            admission: match self.body {
                DefBody::Checked(_) | DefBody::Sealed | DefBody::Symbol(_) => Admission::Checked,
                DefBody::Assumed | DefBody::Withheld => Admission::Assumed,
            },
            unfold_rank: self.unfold_rank,
            home: self.home,
        }
    }

    /// This definition's record as admitted ON TRUST (`crate::trust`): the SCOPE pass on its type and
    /// body (bound indices, known items at their level arity, levels in scope and small, no
    /// metavariable), and no other check; then an EMPTY trace (what the scope pass read is not a check's evidence,
    /// and a trusted verdict is not this session's to re-validate), and [`Admission::Trusted`].
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<Def, Error> {
        let nlevels =
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
        st.met.begin(self.block);
        in_scope(view, st, &self.name, nlevels, self.ty, self.body)?;
        Ok(Def {
            admission: Admission::Trusted,
            ..self.finish(Trace::default())
        })
    }
}

impl PreparedData {
    /// This declaration's record as admitted ON TRUST (`crate::trust`): the scope pass
    /// on every term of the signature at its context's depth (as for a definition; indices in
    /// scope are already a condition of its shape) and on its universe, with the declaration's own
    /// sorts visible throughout — more than the signature check allows in external positions, whose
    /// invisibility there is how positivity is enforced: positivity is that check's, not claimed
    /// here —, the derived declaration as prepared,
    /// an empty trace, [`Admission::Trusted`] — and no
    /// check of the signature's typing, the boundaries or the derived terms. A signature whose
    /// shape did not allow deriving is refused (the check would have rejected it: nothing can
    /// stand in for the declaration), as is one whose preparation stopped at a limit (as the
    /// check refuses it).
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<DataDecl, Error> {
        let name = self.sig.sorts.first().map_or("?", |s| s.name.as_str());
        let mut decl = match self.derived {
            Ok(decl) => decl,
            Err(NotDerived::Shape(why)) => {
                return Err(Error::new(
                    ErrorKind::InvalidSignature,
                    format!(
                        "the data declaration `{name}` cannot be admitted on trust: its signature has a shape no eliminator can be derived for ({why}), which the check would have rejected too"
                    ),
                ));
            }
            Err(NotDerived::Limit(refusal)) => return Err(refusal),
        };
        let own = view.with_own_data(&decl);
        let nlevels =
            u32::try_from(self.sig.level_names.len()).expect("level parameter count fits u32");
        let ev = own.ev_in(st);
        // (the declared universe is a level, not a term of the signature: it is wrapped as `Type ℓ`)
        let universe = view.terms.level(self.sig.level.clone());
        let mut terms = crate::data::sig_terms(&self.sig);
        let universe = view.terms.add(crate::syntax::Tm::Type(universe));
        terms.push((universe, Place::Term, Vars { all: 0, dims: 0 }));
        st.met.begin(decl.block);
        for (t, place, vars) in terms {
            crate::scope::scope_ok_at(&ev, st, t, place, vars, nlevels)
                .map_err(|e| e.after(format!("in the signature of `{name}`: ")))?;
        }
        decl.mentions = self.header.mentions;
        decl.admission = Admission::Trusted;
        Ok(decl)
    }
}

impl PreparedRecord {
    /// This record's declaration as admitted ON TRUST (`crate::trust`): the scope pass
    /// on each parameter and field type in its context and on its universe,
    /// empty trace, [`Admission::Trusted`], and no other check.
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<RecordDecl, Error> {
        let mut decl = self.decl;
        let ts = view.terms;
        let ev = view.ev_in(st);
        let np = u32::try_from(decl.params.len()).expect("parameter count fits u32");
        let universe = ts.add(crate::syntax::Tm::Type(ts.level(decl.level.clone())));
        let scoped = (0..decl.params.len())
            .map(|k| (ts.field(decl.params, k).1, k as u32))
            .chain((0..decl.fields.len()).map(|i| (ts.field(decl.fields, i).1, np + i as u32)))
            .chain([(universe, 0)]);
        st.met.begin(decl.block);
        for (t, depth) in scoped {
            let vars = Vars {
                all: depth,
                dims: 0,
            };
            crate::scope::scope_ok_at(&ev, st, t, Place::Term, vars, decl.level_params)
                .map_err(|e| e.after(format!("in the declaration of `{}`: ", decl.name)))?;
        }
        decl.mentions = self.header.mentions;
        decl.admission = Admission::Trusted;
        Ok(decl)
    }
}

/// The items mentioned by the terms reachable from `roots` —
/// exactly what the item's terms reach, never the unreachable scratch its block may also hold
/// (which can name items that do not exist). `own` is left out. A native literal mentions the
/// data declaration its extension's literals are bound to (`natives`): typing it, peeling it and
/// comparing it read that declaration's interface; a literal whose
/// extension is unbound mentions nothing and is refused by the scope pass anyway. `low`: where the item's own block
/// begins ([`Terms::for_each_reachable_mostly_from`]); `u32::MAX` keeps every mark in the hash set.
fn mentions_in(
    terms: &Terms,
    natives: &crate::native::NativeBindings,
    low: u32,
    roots: &[TmId],
    own: Option<ItemRef>,
) -> Vec<ItemRef> {
    use crate::syntax::Tm;
    let mut out: Vec<ItemRef> = Vec::new();
    terms.for_each_reachable_mostly_from(low, roots, |_, node| {
        let r = match node {
            Tm::Def(d, _) | Tm::CofSym(d) => ItemRef::Def(d),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => ItemRef::Data(s.data),
            Tm::Con(c, _) | Tm::PathCon(c, _) => ItemRef::Data(c.data),
            Tm::RecordTy(r, _) => ItemRef::Record(r),
            Tm::Lit(l) => match natives.sort_of(terms.get_lit(l).ext) {
                Some(sort) => ItemRef::Data(sort.data),
                None => return,
            },
            _ => return,
        };
        if Some(r) != own {
            out.push(r);
        }
    });
    out.sort_unstable();
    out.dedup();
    // (a copy: under mimalloc `shrink_to_fit` may keep the block, and the list lives as long as the item)
    out.as_slice().to_vec()
}

/// [`Globals::begin_checking`]'s refusal of a list that is not its items in the order prepared.
#[cold]
#[inline(never)]
fn listed_out_of_place(p: &PreparedItem, before: Bound) -> ! {
    let kind = match p.item() {
        ItemRef::Def(_) => "definition",
        ItemRef::Data(_) => "data declaration",
        ItemRef::Record(_) => "record",
    };
    let was = p.header().bound;
    panic!(
        "begin_checking: the {kind} `{}` is LISTED OUT OF ITS PLACE: when it was prepared {} \
         definition(s), {} data declaration(s) and {} record(s) stood before it, and the list \
         puts {}, {} and {} before it (the session's installed items and the items listed \
         earlier) — a load's list holds its prepared items once each, in the order the \
         `prepare_…` calls made them, starting after the session's installed items (an earlier \
         item was left out, or this one was listed twice or in another order, or a call before it \
         panicked and kept its id: then call `abandon_prepared` and prepare again); list the items \
         in the order prepared",
        p.names().first().copied().unwrap_or("?"),
        was.defs,
        was.datas,
        was.records,
        before.defs,
        before.datas,
        before.records
    )
}

impl Globals {
    /// A table holding only the built-in prelude (`prelude.rs`: `Fiber`, `IsContr`, `Equiv`),
    /// taken unchecked and occupying the first [`DefId`]s and names. (Installed up front rather than on first
    /// use, so that what a front door admits never depends on what was admitted before it.) It has no kernel
    /// behind it until [`Globals::before`]. Each `Globals` has an identity of its own.
    /// Its term arena is sized for this process (`ArenaCapacity::for_this_process`); a
    /// process that keeps several sessions open under an address-space
    /// limit sizes them itself ([`Globals::with_limits`], `Limits::with_arena`). Its tasks run under
    /// [`Limits::on`]'s limits: `stack` is the budget of the thread that the session is used on.
    ///
    /// # Panics
    /// If the session's arena cannot be reserved, or has no room for the prelude
    /// ([`Globals::try_with_limits`] reports those instead).
    ///
    /// It admits nothing but on trust until a kernel stands behind it ([`Globals::before`]).
    pub fn on(stack: StackBudget) -> Globals {
        Globals::with_limits(Limits::on(stack))
    }

    /// As [`Globals::on`], with each task under `limits` — a smaller
    /// memory budget, or the stack budget of
    /// the thread this session's front doors will run on (`Limits::with_stack`; a session is
    /// used on the thread whose budget it carries — checked when a task opens and when a data
    /// declaration is prepared).
    ///
    /// # Panics
    /// If the session's term arena cannot be reserved (`limits.arena_capacity()`; an address-space limit
    /// below it is the usual cause) — with the operating system's reason — or has no room for the
    /// prelude; a driver that wants to report that and exit uses [`Globals::try_with_limits`].
    pub fn with_limits(limits: Limits) -> Globals {
        Globals::try_with_limits(limits).unwrap_or_else(|e| panic!("cannot open a session: {e}"))
    }

    /// As [`Globals::with_limits`], reporting an arena that cannot be reserved instead of panicking,
    /// and likewise an arena with no room for the prelude. (Wherever the arena fills, the process's
    /// panic hook is called before the `Err` comes back.)
    pub fn try_with_limits(limits: Limits) -> Result<Globals, antt_appendvec::ReserveError> {
        use antt_appendvec::ReserveError::NoRoom;
        let made = || Terms::with_capacity(limits.arena_capacity());
        let terms = crate::store::catch_resource_limit(made).map_err(|_| NoRoom)??;
        // the built-in prelude is fixed text, not the user's: the step limit and the byte budget apply
        // from the caller's first item on
        let mut g = Globals {
            token: SessionToken::new(),
            terms,
            own: Arc::new(Held::nothing(&Arc::new(Tables {
                defs: Rows::new(),
                datas: Rows::new(),
                records: Rows::new(),
                behind: None,
                decided_by: None,
                named: Box::new(Shelves {
                    all: std::array::from_fn(|_| Shelf::default()),
                    giving: Mutex::default(),
                    poisoned: AtomicBool::default(),
                }),
                marks: Box::new(AtomicU64::new(NOBODY + 1)),
                ids: Default::default(),
                prelude: None,
                natives: crate::native::NativeBindings::unbound(Default::default()),
                names: None,
                carried: None,
            }))),
            is_a_hand: false,
            promise: None,
            foretold: Cell::new(None),
            reserved: Default::default(),
            chosen: Cell::default(),
            named_last: Default::default(),
            unfold_rank: 0,
            home: 0,
            prepared: 0,
            abandoned: 0,
            settled: 0,
            groups: Vec::new(),
            task_limits: limits.with_no_step_limit().with_max_bytes(u64::MAX),
        };
        crate::store::catch_resource_limit(|| crate::prelude::install(&mut g)).or(Err(NoRoom))?;
        g.task_limits = limits;
        Ok(g)
    }

    /// This session with `natives` as its enabled native extensions
    /// ([`crate::native`]) — what
    /// `--allow-native-ext` selected, or the empty set it starts with. The set is part of
    /// the session's identity, so it is fixed before anything but the built-in prelude is
    /// admitted.
    ///
    /// # Panics
    /// If a client's item has already been admitted (or prepared) into this session.
    pub fn with_natives(mut self, natives: crate::native::NativeSet) -> Globals {
        assert!(
            self.holds_only_prelude() && self.behind().is_none(),
            "Globals::with_natives: the enabled native extensions are fixed before any item is admitted or a kernel is put behind"
        );
        self.tables_mut().natives = crate::native::NativeBindings::unbound(natives);
        self
    }

    /// This session with `kernel` behind it ([`crate::behind`]). Its yes is taken unchecked, so this asks for the grant, and the trust report names its type.
    pub fn before<K: Behind + 'static>(mut self, _: TrustedAdmission, kernel: K) -> Globals {
        assert!(self.holds_only_prelude(), "Globals::before: items are in");
        let t = self.tables_mut();
        assert!(
            t.behind.is_none(),
            "Globals::before: it has a kernel behind"
        );
        t.behind = Some(Arc::new(kernel));
        t.decided_by = Some((std::any::TypeId::of::<K>(), std::any::type_name::<K>()));
        self
    }

    /// [`Behind::seconded`] of the kernel behind.
    pub fn seconded(&self) -> Option<[u64; 2]> {
        self.own.tables.behind.as_ref()?.seconded()
    }

    /// Of the kernel behind this session, if it has one, the calls that tell it nothing.
    pub fn behind(&self) -> Option<&dyn crate::behind::Copies> {
        Some(&**self.own.tables.behind.as_ref()?)
    }

    /// This session with `write` as the way names are written in whatever is printed over its items:
    /// the terms that the kernel's refusals show (a name that a message states directly is put
    /// in as it is), and whatever else a printer over [`Globals::items`] prints, unless it is told otherwise
    /// (`antt_text::print::Printer::writing_names`). The kernel takes any string for a name;
    /// a front end whose language cannot spell every string bare says here how it spells the rest,
    /// so that what is printed for its users reads back. It bears on printed text and nothing else.
    ///
    /// # Panics
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    pub fn writing_names(mut self, write: crate::published::NameWriter) -> Globals {
        self.tables_mut().names = Some(write);
        self
    }

    /// This session with `it` carried for its front end, which finds it by [`Items::carried`]. This crate never looks into it.
    ///
    /// # Panics
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    pub fn carrying(mut self, it: Box<crate::published::Carried>) -> Globals {
        self.tables_mut().carried = Some(it);
        self
    }

    /// The native extensions this session has enabled (empty unless [`Globals::with_natives`]
    /// gave some).
    pub fn natives(&self) -> crate::native::NativeSet {
        self.own.tables.natives.set()
    }

    /// The enabled set together with the sorts bound to it so far.
    pub fn native_bindings(&self) -> &crate::native::NativeBindings {
        &self.own.tables.natives
    }

    /// Bind the enabled extension `ext`'s scalar literals to the data type they inhabit:
    /// the admitted sort `sort`, which must bear the
    /// name the extension gives ([`crate::native::ScalarLiterals::sort`]). From then on a literal of `ext` is a closed
    /// canonical form of that sort — it infers the sort as its type, and every rule that matches
    /// on the sort's constructors peels literals. The declaration must have the shape that makes a
    /// peeled layer a well-typed constructor term, with nothing else to check but its proof fields' types: ONE sort, no level
    /// parameters, no parameters, no indices, no constructor with dimensions, every field of
    /// every constructor a plain recursive field (the sort itself), of a sort bound earlier, or a
    /// proof field ([`crate::native::Field::Proof`]) whose type reaches no definition that may be
    /// stuck at closed arguments, the
    /// constructors' fields exactly the extension's declared shape
    /// ([`crate::native::ScalarLiterals::shape`]), and the extension's witness a literal that opens
    /// all the way down to constructors. Called by whoever admitted the extension's module (the
    /// elaborator, after `Prim/Native/<Name>.antt`), once.
    ///
    /// # Panics
    /// While a prepared item is outstanding or a load is being checked, as a one-shot door does: an
    /// item's mentions are computed from the bindings when it is prepared, so one prepared before
    /// this call would lack the mention of its literals' data type. If the extension's code panics over
    /// its witness, the sort is left unbound.
    ///
    /// Errors: `ext` not enabled or without scalar literals, or already bound, or the sort bound
    /// to another extension or a bound operation's result (`Internal`); `sort` not a sort bearing
    /// the name the extension gives for its literals' sort (`UnknownData`); the declaration not of
    /// that shape, or a witness that does not open (`InvalidSignature`, saying which rule).
    pub fn bind_native_literals(
        &mut self,
        ext: crate::native::ExtIx,
        sort: crate::syntax::SortRef,
    ) -> Result<(), Error> {
        self.refuse_while_prepared("Globals::bind_native_literals", None);
        self.refuse_in_a_group("Globals::bind_native_literals");
        let internal = |m: String| Error::new(ErrorKind::Internal, m);
        let nb = &self.own.tables.natives;
        let name = nb.name(ext).ok_or_else(|| {
            internal(format!(
                "bind_native_literals: extension #{} is not enabled",
                ext.index()
            ))
        })?;
        let scalar = nb.scalar(ext).ok_or_else(|| {
            internal(format!(
                "bind_native_literals: extension {name:?} has no scalar literals"
            ))
        })?;
        if nb.sort_of(ext).is_some() {
            return Err(internal(format!(
                "bind_native_literals: extension {name:?} is already bound"
            )));
        }
        // the caller hands over the sort it admitted; the extension names the sort its literals
        // are FOR — the two must agree, so that a binding is never to "whatever got that name"
        let sort_name = scalar.sort();
        let named_so = (self.data(sort.data))
            .and_then(|d| d.sorts.get(sort.sort as usize))
            .is_some_and(|s| *s.name == *sort_name);
        if !named_so {
            return Err(Error::new(
                ErrorKind::UnknownData,
                format!(
                    "native extension {name:?}: sort #{}.{} is not an admitted data type named `{sort_name}`, the sort its literals inhabit",
                    sort.data.0, sort.sort
                ),
            ));
        }
        if let Some(other) = nb.ext_of(sort) {
            return Err(internal(format!(
                "bind_native_literals: `{sort_name}` is already bound to extension {:?}",
                nb.name(other).unwrap_or("?")
            )));
        }
        if nb.ops().iter().any(|o| o.result == sort) {
            return Err(internal(format!(
                "bind_native_literals: `{sort_name}` is already the result type of a bound native operation, so it cannot be given literals"
            )));
        }
        let decl = held(self.datas(), sort.data.0);
        let refuse = |why: &str| {
            Err(Error::new(
                ErrorKind::InvalidSignature,
                format!(
                    "native extension {name:?}: `{sort_name}` cannot carry scalar literals: {why} (a literal's sort must be a single, inhabited sort with no level parameters, parameters, indices or higher constructors, whose constructors' fields are each the sort itself, a sort that already carries literals or a proof field, as in the extension's declared shape)"
                ),
            ))
        };
        if decl.nsorts() != 1 {
            return refuse("it is one of several mutually defined sorts");
        }
        if decl.level_params != 0 {
            return refuse("it has level parameters");
        }
        if decl.nparams() != 0 {
            return refuse("it has parameters");
        }
        if !decl.is_plain() {
            return refuse("it has indices or a constructor with dimensions");
        }
        // the declaration's constructors are exactly the shape the extension's `peel` speaks in
        // (so every peel within that shape is a constructor OF THIS DECLARATION applied to literals
        // of its fields' sorts and the elements of its proof fields)
        use crate::{data::FieldKind, native::Field, syntax::Tm};
        let shape = scalar.shape();
        let declared: Vec<usize> = decl.cons.iter().map(|c| c.fields.len()).collect();
        if !declared.iter().copied().eq(shape.iter().map(|c| c.len())) {
            return refuse(&format!(
                "its constructors' arities {declared:?} are not the shape the extension peels into, {shape:?}"
            ));
        }
        let mut fields = Vec::with_capacity(shape.len());
        for (con, wanted) in decl.cons.iter().zip(shape) {
            let mut exts = Vec::with_capacity(wanted.len());
            for (k, want) in wanted.iter().enumerate() {
                let ty = self.terms.field(con.fields, k).1;
                let of = match (con.kinds[k], self.terms.get(ty)) {
                    (FieldKind::Rec { arity: 0, .. }, _) => Some((Some(ext), Field::Own)),
                    (FieldKind::Ext, Tm::DataTy(s, _)) if nb.ext_of(s).is_some() => {
                        (nb.ext_of(s)).and_then(|e| Some((Some(e), Field::Of(nb.name(e)?))))
                    }
                    (FieldKind::Ext, _) => Some((None, Field::Proof)),
                    _ => None,
                };
                match of {
                    // whether a proof field's type computes must not turn on which file asks
                    Some((None, is)) if is == *want => match self.reaches_what_may_be_stuck(ty) {
                        None => exts.push(None),
                        Some(stuck) => {
                            return refuse(&format!(
                                "the type of field {} of constructor `{}` reaches `{stuck}`, which has no body to compute by and is no native operation",
                                k + 1,
                                con.name
                            ));
                        }
                    },
                    Some((e, is)) if is == *want => exts.push(e),
                    _ => {
                        return refuse(&format!(
                            "field {} of constructor `{}` is not what the extension peels into, {want:?}",
                            k + 1,
                            con.name
                        ));
                    }
                }
            }
            fields.push(exts);
        }
        // (before binding: no catch_unwind covers these calls, so a panic here could not undo a binding)
        if !scalar.is_canonical(&scalar.witness()) {
            return refuse("the payload that the extension names as a witness is not canonical");
        }
        // an empty sort has no literal that opens all the way down, and one of it would be a new inhabitant (soundness-ledger I12)
        if !self.binds(ext, None, ItemRef::Data(sort.data)) {
            return refuse(
                "the kernel does not bind it: its shape or its proof field is not the extension's",
