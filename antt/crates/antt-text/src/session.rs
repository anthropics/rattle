// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checking session: a [`Globals`] driven from text. [`Session::load`] parses a file and
//! submits its definitions to the kernel in order, stopping at the first error.

use crate::ast::{Clause, Decl, Span};
use crate::lexer::{LineMap, blocks, check_characters, lex, line_col};
use crate::names::quoting;
use crate::parser::Parser;
use crate::pool::{Checked, Pool, Schedule};
use crate::print::{Names, Printer};
use crate::refusal::Refusal;
use crate::scope::{Declared, DeclaredName, KnownCon, NameEnv, Scope};
use crate::{FrontError, FrontErrorKind};
use antt_terms::globals::{Checking, DefBody, ItemRef, PreparedItem, TaskCost};
use antt_terms::store::{ResourceLimitExceeded, catch_resource_limit};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};

/// The β-normal form of a definition that has a body.
pub type Normalizes = fn(&Globals, DefId) -> Result<TmId, Refusal>;

/// What loading a file achieved.
#[derive(Debug)]
pub struct Outcome {
    /// Definitions admitted, in order.
    pub admitted: Vec<DefId>,
    /// Data declarations admitted, in order.
    pub datas: Vec<DataId>,
    /// Record declarations admitted, in order.
    pub records: Vec<RecordId>,
}

impl Outcome {
    /// Nothing at all was admitted.
    pub fn is_empty(&self) -> bool {
        self.admitted.is_empty() && self.datas.is_empty() && self.records.is_empty()
    }
}

/// One item of the file after Phase A of [`Session::load`]: prepared by the kernel, not yet
/// checked, with what reporting its verdict and recording its admission will need.
struct Prepared {
    id: ItemRef,
    /// The item's name (a data declaration's first sort): the `definition` of an error in it
    /// and its row in the timings.
    name: String,
    /// Where a kernel error that names no subterm points: the item's name in the source.
    name_span: (usize, usize),
    /// Source span of every term of a definition, for kernel errors that name a subterm (empty
    /// for declarations, whose errors point at the name).
    spans: std::collections::BTreeMap<TmId, Span>,
    /// The top-level names the item declares and where, recorded once it is admitted.
    sites: Vec<(String, Span)>,
    field_sites: Vec<Span>,
    /// How many resolved references had been collected once this item was prepared: if the
    /// kernel rejects it, later items' references are dropped — item by item, they would never
    /// have been resolved.
    refs_end: usize,
}

/// An item of a text with its names resolved, as it is handed to the kernel ([`Session::scoped`]).
pub enum Scoped {
    Def {
        id: DefId,
        name: String,
        levels: Vec<String>,
        ty: TmId,
        body: DefBody,
    },
    Data(DataId, antt_terms::data::DataSig),
    Record(RecordId, antt_terms::record::RecordSig),
}

/// Puts into words why the kernel refuses an item, of which it has given the kind alone ([`Session::wording`]).
pub type Words = fn(&Globals, &Scoped, antt_terms::ErrorKind) -> Option<antt_terms::Error>;

/// One body for [`Session::load_bodies`]: what its items' names begin with, how many it holds, and what a refusal calls it.
pub struct Body<'a> {
    pub bytes: &'a [u8],
    pub under: String,
    pub items: usize,
    pub called: &'a str,
}

#[cfg(test)]
thread_local! {
    /// For a test: what happens between a load's admission and its installing.
    pub(crate) static MEANWHILE: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
}

/// One admitted item, in file order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    Def(DefId),
    Data(DataId),
    Record(RecordId),
}

/// A checking session over the kernel table `G`: its own (`Globals`, the default), or a
/// `&mut Globals` lent by a caller that cannot move its table out.
pub struct Session<G = Globals> {
    globals: G,
    /// Everything admitted so far, in order (definitions and data declarations interleaved).
    items: Vec<Item>,
    /// Per-item admission cost of what was read from a text, in admission order (`antt check --timings`; bench/ notes).
    timings: Vec<Timing>,
    /// For the editor (`crate::ide`): every identifier occurrence the scopes resolved, and where
    /// each top-level name (definition, sort, constructor, record, field) is declared.
    refs: crate::scope::RefSink,
    sites: crate::hashed::TextMap<String, Span>,
    field_sites: Vec<Span>,
    /// The numbers of the last load's checking phase (`antt check --timings`).
    stats: LoadStats,
    /// The signature each data declaration of this session was prepared from, by id (the kernel
    /// keeps only what it derives from it; the binary form of a module, `crate::binary`, carries
    /// the signature itself) — declarations later rejected included, which nobody asks about.
    data_sigs: crate::hashed::Map<DataId, antt_terms::data::DataSig>,
    /// Whether [`Session::load_items`] takes a definition with no body ([`Session::taking_bodyless`]).
    bodyless: crate::binary::Bodyless,
    /// [`Session::numbering`]
    numbering: Option<crate::binary::Numbering>,
    /// What [`Session::scoped`] collects.
    scoped: Option<Vec<Scoped>>,
    /// [`Session::wording`]
    words: Option<Words>,
}

/// How the last [`Session::load`] went, in time: preparing the file (parse, scope, derive,
/// freeze — sequential), then checking it (`pool.rs`).
#[derive(Clone, Debug, Default)]
pub struct LoadStats {
    pub preparing: std::time::Duration,
    pub checking: crate::pool::Stats,
}

/// What admitting one item cost: wall-clock time of the kernel's CHECK (type and body check for a
/// definition; signature check and boundary typing for a data declaration, and with debug assertions also the
/// checks of what was derived, whose TIME is in here though their steps are not — its
/// derivation and the freezing of every item's block happen earlier, when the item is prepared,
/// and are not included) and what its trace
/// recorded — the items whose interfaces it read and the definitions whose bodies it looked
/// through (`docs/parallelism.md`), by name, in first-read order, each at most once per list. A
/// data declaration — a reference to any sort or constructor of a mutual block included — is
/// named by its first sort, the same string as that declaration's own `name`, so every listed
/// name is the `name` of an earlier item. The workload's dependency-graph measurements are
/// computed from these (`bench/workload/README.md`).
#[derive(Clone, Debug)]
pub struct Timing {
    pub name: String,
    pub item: Item,
    pub micros: u128,
    /// The steps the check's task took (`antt_terms::store::Limits::max_steps`): what the
    /// check cost in a unit that does not move with the machine, the load or the schedule.
    pub steps: u64,
    /// The most row bytes the check's value store held (`Stats::peak_bytes`).
    pub peak_store_bytes: u64,
    /// Each of the store's tables at that peak, in declaration order (`Tables::census`): where
    /// the check's memory went.
    pub store_census: Vec<antt_terms::store::TableCensus>,
    pub interfaces: Vec<String>,
    pub bodies: Vec<String>,
}

/// How Phase B of a load admits the prepared items ([`Session::load_on`] /
/// [`Session::load_trusted`]).
enum Admit<'p> {
    /// each item checked by the kernel, on `pool` under `schedule`
    Check { pool: &'p Pool, schedule: Schedule },
    /// each item admitted on trust, unchecked (`antt_terms::trust`)
    Trust(TrustedAdmission),
}

/// Phase B under a grant of trusted admission: every item admitted in file order on this thread
/// (each one's mentions are earlier items or already installed, so in that order everything an
/// item needs is published), none checked. `stack` is this thread's budget: the scope pass, the one
/// kernel pass such an item gets, recurses on the term's nesting and probes it. The fates are
/// shaped as the pool's: `Admitted` with no cost; `Rejected` for an item whose names are taken or
/// whose data signature nothing can be derived for; `Panicked` if admitting it panicked (caught
/// here as the pool catches a check's, so that the caller installs what precedes it before
/// re-raising it); everything after either `NotChecked`.
fn admit_on_trust(
    checking: Checking,
    items: Vec<PreparedItem>,
    grant: TrustedAdmission,
    stack: antt_terms::stack::StackBudget,
) -> (Checking, Vec<Checked>, crate::pool::Stats) {
    let mut fates: Vec<Checked> = Vec::with_capacity(items.len());
    {
        // the worker's arena is a scratch over the session's shared arena, dropped with this
        // block before the caller's finish_checking
        let mut worker = checking.worker(stack);
        let mut items = items.into_iter();
        for item in items.by_ref() {
            let t = std::time::Instant::now();
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                worker.admit_trusted(grant, item)
            }));
            match outcome {
                Ok(Ok(())) => fates.push(Checked::Admitted {
                    micros: t.elapsed().as_micros(),
                    cost: TaskCost::default(),
                }),
                Ok(Err(error)) => {
                    fates.push(Checked::Rejected {
                        // (only the scope pass ran, which shows no term)
                        error: Refusal::of_words(error),
                        unworded: false,
                        micros: t.elapsed().as_micros(),
                        cost: TaskCost::default(),
                    });
                    break;
                }
                Err(panic) => {
                    fates.push(Checked::Panicked(panic));
                    break;
                }
            }
        }
        fates.extend(items.map(|_| Checked::NotChecked));
    }
    let stats = crate::pool::Stats {
        threads: 1,
        available: 1,
        ..crate::pool::Stats::default()
    };
    (checking, fates, stats)
}

impl Session {
    /// A fresh session. The kernel's built-in prelude (`Fiber`, `IsContr`, `Equiv` —
    /// `docs/kernel/universe.md`) comes with the kernel's table, so those names resolve in every
    /// file and no file may redefine them; they are not among the session's [`Session::items`].
    /// Its tasks run under the kernel's default limits and probe `stack`, the budget of the thread
    /// that it is made and used on (`antt_terms::with_large_stack` hands it over): an item that
    /// recurses deeper is rejected with `ResourceLimit`, not a stack overflow. Panics if the arena cannot be reserved; to
    /// report that instead, call `Globals::try_with_limits`, then [`Session::with_globals`].
    ///
    /// It has no kernel, so it refuses every item: `antt_elab::session::kernel::core_session` makes a session that checks.
    pub fn on_stack(stack: antt_terms::StackBudget) -> Session {
        Session::with_globals(Globals::on(stack))
    }

    /// A fresh session over a kernel table the caller configured — [`Globals::with_limits`]
    /// for another memory budget or stack budget. Unless a kernel is behind the table ([`Globals::before`]), it refuses every item.
    ///
    /// # Panics
    /// If the table holds anything but the kernel's prelude.
    pub fn with_globals(globals: Globals) -> Session {
        assert!(
            globals.holds_only_prelude(),
            "Session::with_globals: the table must hold nothing but the kernel's prelude"
        );
        Session {
            globals,
            items: Vec::new(),
            timings: Vec::new(),
            refs: Default::default(),
            sites: Default::default(),
            field_sites: Vec::new(),
            stats: LoadStats::default(),
            data_sigs: Default::default(),
            bodyless: Default::default(),
            numbering: None,
            scoped: None,
            words: None,
        }
    }
}

/// The table a session holds as `G`. (Functions with the bound written out, so that this file
/// need not import the `Borrow` traits: with them in scope, `self.refs.borrow_mut()`, on an
/// `Rc<RefCell<…>>`, would resolve to the trait's method and not `RefCell`'s.)
fn table<G: std::borrow::Borrow<Globals>>(held: &G) -> &Globals {
    held.borrow()
}

fn table_mut<G: std::borrow::BorrowMut<Globals>>(held: &mut G) -> &mut Globals {
    held.borrow_mut()
}

impl<G: std::borrow::BorrowMut<Globals>> Session<G> {
    /// How the last load went, in time.
    pub fn stats(&self) -> &LoadStats {
        &self.stats
    }

    /// Every identifier occurrence resolved so far (`crate::scope::Ref`), in source order of
    /// resolution — including those of a declaration that was then rejected.
    pub fn refs(&self) -> Vec<crate::scope::Ref> {
        self.refs.borrow().clone()
    }

    /// Where the top-level name `name` is declared in the loaded text: its name at the head of
    /// its type signature, its `data`/`record` header, or its constructor line — a constructor
    /// by its sort, `X.c`, the one spelling that is unique (`docs/kernel/signatures.md`, "Names").
    pub fn site(&self, name: &str) -> Option<Span> {
        self.sites.get(name).copied()
    }

    /// Where record fields are declared (by position only: field names are per record).
    pub fn field_sites(&self) -> &[Span] {
        &self.field_sites
    }

    pub fn globals(&self) -> &Globals {
        table(&self.globals)
    }

    /// A session over a table that ALREADY holds items (the kernel's prelude and whatever an
    /// elaborator or earlier loads admitted): a text loaded into it resolves the names it does not
    /// declare against that table (`Globals::lookup`), so a module's core text can name the
    /// items of the modules before it. What [`Session::with_globals`] is for a fresh table.
    pub fn on_globals(globals: G) -> Session<G> {
        Session {
            globals,
            items: Vec::new(),
            timings: Vec::new(),
            refs: Default::default(),
            sites: Default::default(),
            field_sites: Vec::new(),
            stats: LoadStats::default(),
            data_sigs: Default::default(),
            bodyless: Default::default(),
            numbering: None,
            scoped: None,
            words: None,
        }
    }

    /// This session with `words` for the refusals of a text's items. What it finds is told in place of the kind alone.
    #[must_use]
    pub fn wording(mut self, words: Words) -> Session<G> {
        self.words = Some(words);
        self
    }

    /// This session with its binary loads ([`Session::load_items`], [`Session::load_items_trusted`])
    /// told what to do with a definition that has no body: refused unless this says otherwise.
    #[must_use]
    pub fn taking_bodyless(mut self, bodyless: crate::binary::Bodyless) -> Session<G> {
        self.bodyless = bodyless;
        self
    }

    /// This session with each of its binary loads ([`Session::load_items`], [`Session::load_items_trusted`]) told which numbers the
    /// definitions that it prepares get. Unless this is called they get the number that the kernel's table was last given.
    #[must_use]
    pub fn numbering(mut self, numbering: crate::binary::Numbering) -> Session<G> {
        self.numbering = Some(numbering);
        self
    }

    /// The table (or the `&mut` to it) back, with everything this session admitted in it.
    pub fn into_globals(self) -> G {
        self.globals
    }

    /// Everything admitted so far, in file order.
    pub fn items(&self) -> &[Item] {
        &self.items
    }

    /// Per-item admission cost of what was read from a text, in file order.
    pub fn timings(&self) -> &[Timing] {
        &self.timings
    }

    fn note_timing(&mut self, name: &str, item: Item, micros: u128, cost: TaskCost) {
        use antt_terms::trace::ReadKind;
        let trace = match item {
            Item::Def(d) => table(&self.globals).def(d).map(|x| &x.trace),
            Item::Data(d) => table(&self.globals).data(d).map(|x| &x.trace),
            Item::Record(r) => table(&self.globals).record(r).map(|x| &x.trace),
        };
        let (mut interfaces, mut bodies) = (Vec::new(), Vec::new());
        for r in trace.into_iter().flat_map(|t| &t.reads) {
            let dep = table(&self.globals).items().name_of(r.item());
            let dep = dep.expect("what was read is held").to_string();
            let def = |d| table(&self.globals).def(d).map(|it| it.body);
            let symbol =
                matches!(r.item(), ItemRef::Def(d) if matches!(def(d), Some(DefBody::Symbol(_))));
            match r.kind {
                ReadKind::Interface => interfaces.push(dep),
                ReadKind::Body if symbol => {}
                ReadKind::Body => bodies.push(dep),
                // (the ordinary read of the same item is recorded beside it; a rank is neither)
                ReadKind::Answer | ReadKind::Rank => {}
            }
        }
        self.timings.push(Timing {
            name: name.to_string(),
            item,
            micros,
            steps: cost.steps,
            peak_store_bytes: cost.peak_store_bytes,
            store_census: cost.store_census,
            interfaces,
            bodies,
        });
    }

    /// The whole session printed back as a file in the text format (what the round-trip test
    /// and `antt print` of a core file use). `stack` is the calling thread's budget ([`print_def_term`]).
    /// `Err` with `ResourceLimit` names the first item that nests deeper than `stack` can follow.
    pub fn print_all(&self, stack: StackBudget) -> Result<String, Refusal> {
        let items: Vec<ItemRef> = (self.items.iter())
            .map(|item| match *item {
                Item::Def(d) => ItemRef::Def(d),
                Item::Data(d) => ItemRef::Data(d),
                Item::Record(r) => ItemRef::Record(r),
            })
            .collect();
        // (no bound: an item read from a text is no larger as a tree than that text)
        print_items_of_at_most(table(&self.globals), &items, stack, u64::MAX)
    }

    /// Parse `src` and admit its definitions in order. On error nothing later is attempted; what
    /// was admitted before the error stays admitted.
    ///
    /// Two phases (`docs/parallelism.md`, stage two): first every item of the file is parsed,
    /// scoped against the names declared before it, and PREPARED — its terms built and frozen into
    /// its block, its kernel id fixed, a data declaration's sorts, constructors and eliminators
    /// derived — without anything being checked; then the prepared items are checked and
    /// published in file order. A text with a forbidden character anywhere in it, or with a token
    /// before its first declaration, is refused before any of that. Otherwise the outcome, the
    /// error, the refs and sites collected and what ends up admitted are exactly what admitting
    /// item by item would give: preparing stops
    /// at the first item that cannot be prepared (a parse or scope error, a duplicate name),
    /// checking stops at the first item the kernel rejects, and the earlier of the two in the file
    /// is the error — an item the kernel rejects precedes any item that could not be prepared,
    /// since only items before that one are submitted.
    pub fn load(&mut self, src: &str) -> Result<Outcome, FrontError> {
        self.load_on(src, &Pool::new(0), Schedule::Fifo)
    }

    /// [`Session::load`] with the checking phase run on `pool`'s threads as well as this one,
    /// under `schedule` (`pool.rs`): items starting as soon as everything they mention is
    /// admitted. The outcome, the error, the refs and the resulting table are the same for every
    /// pool and schedule. The pool may be shared with other sessions; their loads take turns.
    pub fn load_on(
        &mut self,
        src: &str,
        pool: &Pool,
        schedule: Schedule,
    ) -> Result<Outcome, FrontError> {
        self.load_guarded(src, Admit::Check { pool, schedule })
    }

    /// [`Session::load`] with every prepared item ADMITTED ON TRUST instead of checked
    /// (`antt_terms::trust`; `grant` is the user's grant of it): Phase A as always — the whole
    /// text parsed, scoped and prepared, so a text that does not read back admits nothing — then
    /// each item installed in file order with no CHECK task — its names still required to be
    /// free, the kernel's scope pass run over its terms (in a task whose cost is not reported),
    /// nothing typed. The outcome and the resulting table are those [`Session::load`] gives for a text
    /// whose every item the kernel admits; the timings record no steps. The text-format twin of
    /// [`Session::load_items_trusted`], which is what antt-elab's artifact loader uses for a file
    /// of the cache; this one is exercised by the crate's tests of the
    /// trusted door.
    pub fn load_trusted(
        &mut self,
        src: &str,
        grant: TrustedAdmission,
    ) -> Result<Outcome, FrontError> {
        self.load_guarded(src, Admit::Trust(grant))
    }

    /// The signature data declaration `x` of this session was prepared from (by a text load or
    /// [`Session::load_items`]); `None` for an id this session did not prepare.
    pub fn data_sig(&self, x: DataId) -> Option<&antt_terms::data::DataSig> {
        self.data_sigs.get(&x)
    }

    /// Load a module's items from their BINARY form (`crate::binary` — what a checked-module
    /// artifact's body holds) instead of from text: every item decoded and prepared in file
    /// order (names interned, references resolved in this session's tables, terms rebuilt in the
    /// arena, data declarations derived by the kernel), then checked on `pool` under `schedule`
    /// and installed as [`Session::load_on`] checks and installs a text's items.
    /// The body goes in
    /// WHOLE OR NOT AT ALL (there is no prefix of a record or of a module's file worth keeping —
    /// unlike a text, whose items before an error are admitted), but for one case: if another hand takes a name while the
    /// items are installed, those before it stay, and [`Session::items`] lists them. One that does not wholly decode
    /// is a `Parse` error naming the byte; an item the kernel rejects is its error, with no
    /// position (there is no text). No refs, sites or timings' positions are recorded.
    ///
    /// `under`: what every item's name must begin with (`crate::binary::decode`; `""` for any name).
    pub fn load_items(
        &mut self,
        bytes: &[u8],
        under: &str,
        pool: &Pool,
        schedule: Schedule,
    ) -> Result<Outcome, FrontError> {
        self.load_items_guarded(bytes, under, Admit::Check { pool, schedule })
    }

    /// [`Session::load_items`] of one body or more, none of which names an item of another, so that the pool checks them side by side: all go in, or none.
    pub fn load_bodies(&mut self, bodies: &[Body<'_>], pool: &Pool) -> Result<Outcome, FrontError> {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let globals = table_mut(&mut self.globals);
            let mut each = bodies.iter().map(|it| {
                let read =
                    crate::binary::decode(it.bytes, globals, &it.under, &self.bodyless, None);
                let read = read.and_then(|read| match read.items.len() == it.items {
                    true => Ok(read),
                    false => Err(crate::binary::DecodeError {
                        offset: 0,
                        message: format!(
                            "its head announces {} items, and its body holds {}",
                            it.items,
                            read.items.len()
                        ),
                        at_a_limit: false,
                    }),
                });
                read.map_err(|e| crate::binary::DecodeError {
                    message: format!("{}: {}", it.called, e.message),
                    ..e
                })
            });
            let first = each.next().expect("one body");
            let all = each.fold(first, |all, more| {
                let (mut all, more) = (all?, more?);
                all.items.extend(more.items);
                all.names.extend(more.names);
                all.data_sigs.extend(more.data_sigs);
                Ok(all)
            });
            let schedule = Schedule::Fifo;
            self.admit_decoded(all, Admit::Check { pool, schedule })
        }));
        self.release_prepared(result)
    }

    /// [`Session::load_items`] with every item ADMITTED ON TRUST instead of checked, as
    /// [`Session::load_trusted`] is to [`Session::load`]: for antt-elab's artifact loader and its
    /// record installer (`Elaborating::install`), which take so what the cache holds, and
    /// nothing else.
    pub fn load_items_trusted(
        &mut self,
        bytes: &[u8],
        under: &str,
        grant: TrustedAdmission,
    ) -> Result<Outcome, FrontError> {
        self.load_items_guarded(bytes, under, Admit::Trust(grant))
    }

    /// [`Session::load_items_trusted`] of some items of a body and not all (`crate::binary::Opened::decode`, which says what `which` and
    /// `after` are): as whole as there.
    pub fn load_some_items_trusted(
        &mut self,
        body: &mut crate::binary::Opened,
        which: &[(usize, u128, crate::binary::Part)],
        after: u128,
        under: &str,
        grant: TrustedAdmission,
    ) -> Result<Outcome, FrontError> {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let bodyless = self.bodyless.clone();
            let globals = table_mut(&mut self.globals);
            let decoded = body.decode(globals, which, after, under, &bodyless);
            let outcome = self.admit_decoded(decoded, Admit::Trust(grant));
            if outcome.is_err() {
                body.forget_the_latest();
            }
            outcome
        }));
        self.release_prepared(result)
    }

    fn load_items_guarded(
        &mut self,
        bytes: &[u8],
        under: &str,
        admit: Admit<'_>,
    ) -> Result<Outcome, FrontError> {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.load_items_inner(bytes, under, admit)
        }));
        self.release_prepared(result)
    }

    /// The end of a guarded load: release whatever it prepared and did not submit, then hand on
    /// its outcome, a caught panic re-raised. The kernel refuses the release while a load is
    /// still being checked. After a panic that can be so, because a helper thread may still hold
    /// the load. The panic being re-raised is then what the caller must see, so the release is
    /// not attempted (the ids stay taken; the caller should drop the session).
    fn release_prepared<R>(&mut self, result: std::thread::Result<R>) -> R {
        let globals = table_mut(&mut self.globals);
        match result {
            Err(panic) => {
                if !globals.load_in_flight() {
                    globals.abandon_prepared();
                }
                std::panic::resume_unwind(panic)
            }
            Ok(r) => {
                globals.abandon_prepared();
                r
            }
        }
    }

    fn load_items_inner(
        &mut self,
        bytes: &[u8],
        under: &str,
        admit: Admit<'_>,
    ) -> Result<Outcome, FrontError> {
        let t_prepare = std::time::Instant::now();
        let (bodyless, numbering) = (self.bodyless.clone(), self.numbering);
        let globals = table_mut(&mut self.globals);
        let decoded = crate::binary::decode(bytes, globals, under, &bodyless, numbering);
        self.stats.preparing = t_prepare.elapsed();
        self.admit_decoded(decoded, admit)
    }

    /// The rest of a binary load: what was decoded and prepared is admitted, or the refusal is worded.
    fn admit_decoded(
        &mut self,
        decoded: Result<crate::binary::Decoded, crate::binary::DecodeError>,
        admit: Admit<'_>,
    ) -> Result<Outcome, FrontError> {
        let decoded = match decoded {
            Ok(d) => d,
            Err(e) => {
                // whatever was half-built is dead scratch; the prepared items' ids are spent
                // by the caller's `release_prepared`
                table_mut(&mut self.globals).discard_open_terms();
                return Err(FrontError {
                    kind: FrontErrorKind::Parse,
                    message: format!("the module's binary form does not read back: {e}"),
                    pos: None,
                    span: None,
                    definition: None,
                    limit: None,
                });
            }
        };
        let refs_end = self.refs.borrow().len();
        let prepared: Vec<Prepared> = decoded
            .items
            .iter()
            .zip(decoded.names)
            .map(|(item, name)| Prepared {
                id: item.item(),
                name,
                name_span: (0, 0),
                spans: Default::default(),
                sites: Vec::new(),
                field_sites: Vec::new(),
                refs_end,
            })
            .collect();
        let outcome = self.admit_prepared(None, decoded.items, prepared, admit)?;
        self.data_sigs.extend(decoded.data_sigs);
        Ok(outcome)
    }

    /// Reads a text and resolves its names, admits nothing, and shows `look` the items up to the first that could not be read, with that error.
    pub fn scoped<R>(
        &mut self,
        src: &str,
        look: impl FnOnce(&Globals, &[Scoped], Option<FrontError>) -> R,
    ) -> R {
        self.scoped = Some(Vec::new());
        // (guarded as `load_guarded` is)
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let (mut declared, mut items, mut prepared) = (Declared::default(), vec![], vec![]);
            let halted = (self.prepare_all(src, &mut declared, &mut items, &mut prepared)).err();
            let seen = self.scoped.take().unwrap_or_default();
            look(table(&self.globals), &seen, halted)
        }));
        self.scoped = None;
        self.release_prepared(result)
    }

    fn saw(&mut self, id: DefId, name: &str, levels: &[String], ty: TmId, body: DefBody) {
        if let Some(seen) = &mut self.scoped {
            seen.push(Scoped::Def {
                id,
                name: name.into(),
                levels: levels.into(),
                ty,
                body,
            });
        }
    }

    fn load_guarded(&mut self, src: &str, admit: Admit<'_>) -> Result<Outcome, FrontError> {
        // however loading ends — including a panic out of the kernel, re-raised here — no
        // prepared-but-unsubmitted item may leave the kernel's id counters ahead of its tables
        // (but for one corner: a panic with a helper thread still holding the load; see
        // `release_prepared`)
        let result =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.load_inner(src, admit)));
        self.release_prepared(result)
    }

    fn load_inner(&mut self, src: &str, admit: Admit<'_>) -> Result<Outcome, FrontError> {
        // ---- Phase A: parse, scope, prepare — the whole file, nothing checked ----
        let t_prepare = std::time::Instant::now();
        let mut declared = Declared::default();
        let mut kernel_items: Vec<PreparedItem> = Vec::new();
        let mut prepared: Vec<Prepared> = Vec::new();
        self.scoped = self.words.map(|_| Vec::new());
        let halted: Option<FrontError> = self
            .prepare_all(src, &mut declared, &mut kernel_items, &mut prepared)
            .err();
        self.stats.preparing = t_prepare.elapsed();
        let outcome = self.admit_prepared(Some(src), kernel_items, prepared, admit)?;
        match halted {
            Some(e) => Err(e),
            None => Ok(outcome),
        }
    }

    /// Phase B of a load: check every prepared item (pool.rs) — or, under a grant of trusted
    /// admission, admit each in file order unchecked — then install them in file order and
    /// build the sequential outcome. `src` is the text the items were read from, for the
    /// position of a kernel error; `None` for items that came from a module's binary form
    /// ([`Session::load_items`]), whose errors name the item only and no flag, and of which
    /// nothing is installed unless every item was admitted, and then all up to a name that another hand has taken.
    fn admit_prepared(
        &mut self,
        src: Option<&str>,
        kernel_items: Vec<PreparedItem>,
        prepared: Vec<Prepared>,
        admit: Admit<'_>,
    ) -> Result<Outcome, FrontError> {
        let (refs, scoped): (Vec<&PreparedItem>, _) =
            (kernel_items.iter().collect(), self.scoped.take());
        let checking = table_mut(&mut self.globals).begin_checking(&refs);
        // this thread checks items too: under the stack budget the session was opened with
        let stack = table(&self.globals).limits().stack;
        let (checking, mut checked, stats) = match admit {
            Admit::Check { pool, schedule } => {
                crate::pool::run(pool, checking, kernel_items, schedule, stack)
            }
            Admit::Trust(grant) => admit_on_trust(checking, kernel_items, grant, stack),
        };
        let whole =
            src.is_some() || (checked.iter()).all(|c| matches!(c, Checked::Admitted { .. }));
        #[cfg(test)]
        MEANWHILE.take().into_iter().for_each(|it| it());
        // (a load that is dropped installs nothing; the caller's `release_prepared` spends its ids)
        let installed = whole.then(|| table_mut(&mut self.globals).finish_checking(checking));
        self.stats.checking = stats;

        // ---- the outcome: the sequential one — items count up to the first not admitted ----
        let mut outcome = Outcome {
            admitted: Vec::new(),
            datas: Vec::new(),
            records: Vec::new(),
        };
        // With helpers, items past the file's first rejection may have been checked too (they
        // were ready before it failed). Their verdicts do not count — the load's outcome is the
        // sequential one — but a kernel PANIC among them is a kernel bug all the same: surfaced
        // in debug builds, so that the tests and the oracle see what a parallel run found, while
        // a release build reports the file's real first error as the sequential checker would.
        if cfg!(debug_assertions) {
            let rejected = checked
                .iter()
                .position(|c| matches!(c, Checked::Rejected { .. }));
            let panicked = checked
                .iter()
                .position(|c| matches!(c, Checked::Panicked(_)));
            if let (Some(r), Some(p)) = (rejected, panicked)
                && p > r
                && let Checked::Panicked(payload) =
                    std::mem::replace(&mut checked[p], Checked::NotChecked)
            {
                std::panic::resume_unwind(payload);
            }
        }
        for (k, (item, fate)) in prepared.into_iter().zip(checked).enumerate() {
            match fate {
                Checked::Admitted { .. } if !whole => {}
                // (what came before it stays, and is listed)
                Checked::Admitted { .. } if src.is_none() && installed == Some(k) => {
                    return Err(FrontError {
                        kind: FrontErrorKind::Kernel(antt_terms::ErrorKind::DuplicateDefinition),
                        message: "another hand took one of its names as it came in".into(),
                        pos: None,
                        span: None,
                        definition: Some(item.name),
                        limit: None,
                    });
                }
                Checked::Admitted { micros, cost } => {
                    assert!(
                        installed.is_some_and(|n| k < n),
                        "an item is reported admitted that the kernel did not install"
                    );
                    let admitted = match item.id {
                        ItemRef::Def(d) => {
                            outcome.admitted.push(d);
                            Item::Def(d)
                        }
                        ItemRef::Data(d) => {
                            outcome.datas.push(d);
                            Item::Data(d)
                        }
                        ItemRef::Record(r) => {
                            outcome.records.push(r);
                            Item::Record(r)
                        }
                    };
                    if src.is_some() {
                        self.note_timing(&item.name, admitted, micros, cost);
                    }
                    for (n, s) in item.sites {
                        self.sites.insert(n, s);
                    }
                    self.field_sites.extend(item.field_sites);
                    self.items.push(admitted);
                }
                Checked::Rejected {
                    error: e, unworded, ..
                } => {
                    assert!(
                        installed.is_none_or(|n| k == n),
                        "the first rejected item is not where the kernel stopped installing"
                    );
                    let g = table(&self.globals);
                    let asked = (self.words.zip(scoped)).filter(|_| unworded);
                    let worded = asked.and_then(|(words, all)| words(g, &all[k], e.kind));
                    let e = worded.map_or(e, |it| Refusal::of(it, g.showing()));
                    // Point at the offending subterm when the kernel names one the item's spans
                    // know (a handle of the prepared term, not of the check's read-back), else
                    // at the item's name.
                    let at = e
                        .term
                        .and_then(|t| item.spans.get(&t))
                        .map_or(item.name_span, |s| (s.start, s.end));
                    // nothing after this item was ever looked at: its references were not resolved
                    self.refs.borrow_mut().truncate(item.refs_end);
                    return Err(FrontError {
                        kind: FrontErrorKind::Kernel(e.kind),
                        limit: e.limit,
                        // (Only antt's own programs check a core text, so a refusal there may name their flag. Items in binary form are also
                        // loaded by programs that link antt-elab, which have no such flag.)
                        message: match src {
                            Some(_) => e.for_the_command(),
                            None => e.message,
                        },
                        pos: src.map(|src| line_col(src, at.0)),
                        span: src.map(|_| at),
                        definition: Some(item.name),
                    });
                }
                Checked::Panicked(panic) => {
                    // the kernel panicked on this item, and on nothing before it: the panic a
                    // sequential load would have died of
                    std::panic::resume_unwind(panic)
                }
                Checked::NotChecked => {
                    unreachable!("an item before the first failure was not checked")
                }
            }
        }
        Ok(outcome)
    }

    /// Phase A of [`Session::load`]: prepare every item of `src` in file order into `prepared`,
    /// registering its names in `declared`, until the end of the file or the first item that
    /// cannot be prepared — whose error is returned (the items before it stay prepared). A
    /// forbidden character anywhere in `src`, or a token before its first declaration, is an error
    /// with nothing prepared.
    fn prepare_all(
        &mut self,
        src: &str,
        declared: &mut Declared,
        kernel_items: &mut Vec<PreparedItem>,
        prepared: &mut Vec<Prepared>,
    ) -> Result<(), FrontError> {
        // first, so that a text with a forbidden character anywhere in it admits nothing
        check_characters(src)?;
        let mut pending: Option<(String, Vec<String>, crate::ast::Raw, Span)> = None;
        // the parser's descent is probed against the budget of the thread this session runs on
        let stack = table(&self.globals).limits().stack;
        let parse_err = |off: usize, message: String| FrontError {
            kind: FrontErrorKind::Parse,
            message,
            pos: Some(line_col(src, off)),
            span: Some((off, off + 1)),
            definition: None,
            limit: None,
        };
        let lines = LineMap::new(src);
        // the kernel's duplicate-name verdict, given here — before anything is submitted — in
        // the kernel's words and at the place its own rejection would have been reported
        let refused = |e: antt_terms::Error, at: Span, definition: &str| FrontError {
            kind: FrontErrorKind::Kernel(e.kind),
            limit: e.limit,
            message: Refusal::of_words(e).message,
            pos: Some(line_col(src, at.start)),
            span: Some((at.start, at.end)),
            definition: Some(definition.to_owned()),
        };
        let blocks = blocks(src);
        // Before the first declaration stand comments and blank lines. A token there is on an
        // indented line, or behind a comment that opens its line: it belongs to no declaration,
        // and passing over it would leave text that reads as checked and is not.
        let first = blocks.first().map_or(src.len(), |b| b.0);
        if let Some((_, at)) = lex(src, 0, first)?.first() {
            return Err(FrontError {
                span: Some((at.start, at.end)),
                ..parse_err(
                    at.start,
                    "this belongs to no declaration: a declaration starts at the beginning of a line, with no space or comment before it".into(),
                )
            });
        }
        for (start, text) in blocks {
            match Parser::clause(src, &lines, start, start + text.len(), stack)? {
                Clause::Data(dc) => {
                    if let Some((prev, _, _, pspan)) = &pending {
                        return Err(parse_err(
                            pspan.start,
                            format!(
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                            ),
                        ));
                    }
                    let (dname, dspan) = dc.names[0].clone();
                    let env = NameEnv {
                        globals: table(&self.globals),
                        declared,
                    };
                    // names first, on the raw names — the kernel's rule and words
                    // (`DataSig::first_unavailable_of`; `docs/kernel/signatures.md` "Names"): sorts
                    // unique among all names, a constructor neither another name of this
                    // declaration nor a definition's, sort's or record's. Decided before any
                    // constructor type is read, so the verdict depends on no later mention and no
                    // refused name is ever in scope while the types are resolved; reported at the
                    // offending occurrence.
                    {
                        let sorts: Vec<&str> = dc.names.iter().map(|(n, _)| n.as_str()).collect();
                        let cons: Vec<&str> = dc.cons.iter().map(|(n, _, _)| n.as_str()).collect();
                        if let Some(clash) = antt_terms::data::DataSig::first_unavailable_of(
                            &sorts,
                            &cons,
                            |n| env.taken(n),
                            |n| env.taken_for_con(n),
                        ) {
                            let (n, twice) = match clash {
                                antt_terms::data::NameClash::Taken(n) => (n, false),
                                antt_terms::data::NameClash::Twice(n) => (n, true),
                            };
                            // the occurrence refused: a taken name's first, a repeated name's second
                            let at = dc
                                .names
                                .iter()
                                .map(|(m, s)| (m, s))
                                .chain(dc.cons.iter().map(|(m, s, _)| (m, s)))
                                .filter(|(m, _)| m.as_str() == n)
                                .nth(usize::from(twice))
                                .map_or(dspan, |(_, s)| *s);
                            let e =
                                antt_terms::data::DataSig::name_error(clash, |n| env.duplicate(n));
                            return Err(refused(e, at, &dname));
                        }
                    }
                    let sig = crate::data::build_sig(src, env, &dc, Some(&self.refs)).map_err(
                        |mut e| {
                            e.definition.get_or_insert_with(|| dname.clone());
                            e
                        },
                    )?;
                    let p = table_mut(&mut self.globals).prepare_data(sig.clone());
                    let id = p.id();
                    if let Some(seen) = &mut self.scoped {
                        seen.push(Scoped::Data(id, sig.clone()));
                    }
                    self.data_sigs.insert(id, sig);
                    for (s, sort) in p.sig().sorts.iter().enumerate() {
                        let sr = SortRef {
                            data: id,
                            sort: s as u32,
                        };
                        declared.insert(&sort.name, DeclaredName::Sort(sr));
                    }
                    let mut sites: Vec<(String, Span)> = dc.names.clone();
                    for (c, (con, (_, cspan, _))) in p.sig().cons.iter().zip(&dc.cons).enumerate() {
                        let known = KnownCon {
                            name: con.name.as_str().into(),
                            cref: ConRef {
                                data: id,
                                con: c as u32,
                            },
                            arity: con.dims.is_empty().then_some(con.fields.len()),
                            sort: SortRef {
                                data: id,
                                sort: con.sort,
                            },
                            sort_name: p.sig().sorts[con.sort as usize].name.as_str().into(),
                            decl_name: p.sig().sorts[0].name.as_str().into(),
                        };
                        // the editor knows a constructor by its sort, `X.c`: unique where the
                        // bare name is not
                        sites.push((known.qualified(), *cspan));
                        declared.insert_con(&con.name, known);
                    }
                    kernel_items.push(PreparedItem::Data(p));
                    prepared.push(Prepared {
                        id: ItemRef::Data(id),
                        name: dname,
                        name_span: (dspan.start, dspan.end),
                        spans: Default::default(),
                        sites,
                        field_sites: Vec::new(),
                        refs_end: self.refs.borrow().len(),
                    });
                }
                Clause::Record(dc) => {
                    if let Some((prev, _, _, pspan)) = &pending {
                        return Err(parse_err(
                            pspan.start,
                            format!(
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                            ),
                        ));
                    }
                    let (rname, rspan) = dc.names[0].clone();
                    let env = NameEnv {
                        globals: table(&self.globals),
                        declared,
                    };
                    let sig = crate::data::build_record_sig(src, env, &dc, Some(&self.refs))
                        .map_err(|mut e| {
                            e.definition.get_or_insert_with(|| rname.clone());
                            e
                        })?;
