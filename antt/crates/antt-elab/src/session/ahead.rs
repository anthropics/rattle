// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies on threads. The walk through a module publishes an abstract definition by its statement, as a promise, and queues its body.
//! When it needs a verdict, or the module ends, the queue is worked off by several threads, and the results are taken in in the order of the text.

use super::walks::{Of, Workers};
use super::*;
use crate::elab::hand::Stand;
use antt_terms::globals::{Kept, Promise};
use antt_terms::syntax::DefId;
use antt_text::digest::HashedAsStored as _;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

/// What the walk has promised of a definition.
#[derive(Clone)]
pub(super) struct Promised {
    pub symbol: DefId,
    symbols_name: String,
    pub holder: String,
    pub held: DefId,
    pub constant: DefId,
    constants_name: String,
    /// the symbol's number in the unfolding order
    pub number: u128,
    /// what the kernel took for the symbol, and for the constant
    pub took: [antt_terms::globals::TaskCost; 2],
}

impl Promised {
    /// of the symbol, the holder and the constant
    pub(super) fn names(&self) -> [&str; 3] {
        [&self.symbols_name, &self.holder, &self.constants_name]
    }
}

/// How the group in hand is admitted: in place, or through a promise.
#[derive(Default)]
pub(super) enum Turn {
    #[default]
    InPlace,
    /// the walk reads its signature; `Some` once it is promised
    Promising(Option<Box<(Promised, Promise)>>),
    /// another thread checks its body; `Some` once it has
    OnAHand(Box<Promised>, Option<Box<FunctionOutcome>>),
    /// the walk takes in what that thread left, and the panics that it caught
    TakingIn(Option<(Box<FunctionOutcome>, Vec<crate::report::Caught>)>),
}

/// A promised group, for the walk.
pub(super) struct Waiting {
    declared: Declared,
    keyed: Option<crate::incr::key::KeyParts>,
    record_use: RecordUse,
    sealed_as: SealedAs,
    row: GlobalId,
    is_built: bool,
    without_the_flag: Option<crate::records::RecordKey>,
    /// where the term arena stood
    at: u32,
    /// the places of its report, its reads and its items in the module's lists
    slots: [usize; 3],
    looked: Vec<GlobalId>,
    watched: [crate::elab::Watched; 2],
}

/// The same, for whoever checks its body.
struct Body {
    group: Scoped,
    stand: Stand,
    place: u32,
    rebinds: Vec<String>,
    promised: Promised,
    /// the earlier bodies of the queue that its text names
    cites: Vec<usize>,
    refused: AtomicBool,
    /// how many refusals the round had when nothing under it was found refused
    clear_at: AtomicUsize,
    is_built: bool,
    work: Mutex<Work>,
}

enum Work {
    Owed(Promise, Box<crate::incr::Recorder>),
    Done(Box<Done>),
    Taken,
}

struct Done {
    /// The type that the run kept, if it kept one, has the promised type's cache hash, which covers bound names and shared nodes, and the kernel did not refuse it ([`Ahead::type_was_not_taken`]).
    /// Less will not do: the promised constant keeps the promised type.
    type_is_as_promised: bool,
    outcome: Box<FunctionOutcome>,
    kept: Result<Kept, Promise>,
    recorder: crate::incr::Recorder,
    caught: Vec<crate::report::Caught>,
    looked: Vec<GlobalId>,
    watched: [crate::elab::Watched; 2],
    missed: Vec<(usize, u32)>,
    asked: Option<usize>,
    asked_around: std::collections::BTreeSet<String>,
    supposed: crate::elab::Supposing,
}

/// What [`Elaborating::admit_recorded`] goes on from, for a group that was promised.
pub(super) struct Resumed {
    pub row: GlobalId,
    pub record_use: RecordUse,
    /// `None`: the group is elaborated again, in place
    pub recorder: Option<crate::incr::Recorder>,
    pub items: Vec<DefId>,
    pub watched: [crate::elab::Watched; 2],
    pub missed: Vec<(usize, u32)>,
    pub supposed: crate::elab::Supposing,
}

/// What a group is run again from ([`Elaborating::may_run_again`]).
pub(super) struct Again {
    keyed: Option<crate::incr::key::KeyParts>,
    names: Vec<(TokIx, GlobalId)>,
    free_names: Vec<(String, Option<String>)>,
    asked: Option<usize>,
    asked_around: std::collections::BTreeSet<String>,
    found: Option<crate::records::RecordKey>,
}

/// What a module's walk has promised, and with what it decides to promise.
#[derive(Default)]
pub(super) struct Ahead {
    /// the group in hand ran in place past a promise, and is to be run again
    pub again: bool,
    /// [`super::to_come::ToCome::chain`]
    pub chain: usize,
    places: Option<Arc<dyn Places>>,
    workers: Option<Arc<Workers>>,
    #[cfg(test)]
    own_workers: Option<walks::Employed>,
    /// the walk's own place, and when it began or its last round ended
    own: Option<usize>,
    began: Option<Instant>,
    /// whoever submits the group in hand waits for its reports
    pub verdict_is_wanted: bool,
    pub turn: Turn,
    /// the kernel refused a body before it checked it, while it compared its type with the promised one. One thread makes no such comparison, so that refusal does not stand.
    pub type_was_not_taken: bool,
    pub resumed: Option<Resumed>,
    waiting: Vec<Waiting>,
    bodies: Vec<Body>,
    of_row: Map<GlobalId, usize>,
    /// the kernel's names of the promised definitions and of their symbols
    names: std::collections::BTreeSet<String>,
    /// what an abstract definition has lately taken
    lately: Duration,
    /// what the walk has spent on the promises that wait
    promising: Duration,
    /// what the rounds so far have taken with their promises, and what their bodies took one by one
    rounds: [Duration; 2],
    /// after how many rounds in a row the first was no less
    in_vain: u32,
    has_promised: bool,
    /// help was at hand when the group in hand came up (asked once, since what is settled for it goes by that)
    is_helped: bool,
    /// the panics that were caught in runs which did not count
    caught: Vec<crate::report::Caught>,
}

#[cfg(test)]
thread_local! {
    /// So many helpers in the checks that this thread runs, and every body that may be is promised, also with none.
    pub(crate) static HELPERS: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// a limit at which each body on this thread is said to have stopped once
    pub(crate) static STOPPED_ONCE: std::cell::Cell<Option<Limit>> = const { std::cell::Cell::new(None) };
    /// how many rounds there were
    pub(crate) static ROUNDS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// how many results were taken, and how many dropped
    pub(crate) static TAKEN: std::cell::Cell<[u32; 2]> = const { std::cell::Cell::new([0; 2]) };
}

#[cfg(test)]
struct Always(AtomicUsize);

#[cfg(test)]
impl Places for Always {
    fn jobs(&self) -> usize {
        1
    }
    fn one_is_idle(&self) -> bool {
        true
    }
    fn one_is_wanted(&self) -> bool {
        false
    }
    fn take(&self) -> Option<usize> {
        self.0
            .try_update(Relaxed, Relaxed, |n| n.checked_sub(1))
            .ok()
    }
    fn give_back(&self, _: usize) {
        self.0.fetch_add(1, Relaxed);
    }
    fn alone_for(&self) -> Duration {
        Duration::ZERO
    }
}

impl Ahead {
    /// A module's walk begins.
    pub(super) fn begins(&mut self, places: Option<Arc<dyn Places>>, workers: Arc<Workers>) {
        #[cfg(test)]
        let (places, workers) = HELPERS.get().map_or((places, workers), |n| {
            let own = walks::Employed::new(n, antt_terms::StackBudget::UNLIMITED, None);
            let workers = Arc::clone(&self.own_workers.insert(own).0);
            (Some(Arc::new(Always(AtomicUsize::new(n + 1)))), workers)
        });
        self.own = places.as_ref().and_then(|it| it.take());
        (self.places, self.began) = (places, Some(Instant::now()));
        self.workers = Some(workers);
    }

    /// [`Places::draws`]
    pub(super) fn is_drawn(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.draws().is_some())
    }

    /// A walk that began with no place takes one when there is one.
    pub(super) fn looks_for_a_place(&mut self) {
        if self.own.is_none() {
            self.own = self.places.as_ref().and_then(|it| it.take());
        }
    }

    /// Whether to promise: help is at hand, and others wait already or it looks worth its price, which is a statement read twice. So short bodies are promised only on a chain
    /// that all wait for. While the rounds have saved no time, the walk goes on alone after each for twice as long.
    fn a_helper_may_come(&self) -> bool {
        let (Some(places), Some(began)) = (&self.places, self.began) else {
            return false;
        };
        let alone_for = match self.in_vain {
            0 if self.has_promised => Duration::ZERO,
            n => places.alone_for() * (1 << n.min(6)),
        };
        match self.waiting.is_empty() {
            false => self.is_helped,
            true => {
                began.elapsed() >= alone_for
                    && self.lately >= places.alone_for() / if self.presses() { 30 } else { 1 }
                    && self.help_is_at_hand()
            }
        }
    }

    fn help_is_at_hand(&self) -> bool {
        let at_hand =
            |it: &Arc<dyn Places>| it.one_is_idle() || it.lend_to_bodies() && self.goes_first();
        self.places.as_ref().is_some_and(at_hand)
    }

    /// Whether its bodies may go before other modules' jobs. (A walk on the calling thread has no chain: beside it all the pool's threads would be one too many.)
    fn goes_first(&self) -> bool {
        let heaviest = |it: &Arc<Workers>| it.is_among_the_heaviest(self.chain);
        self.chain > 0 && self.presses() && self.workers.iter().all(heaviest)
    }

    /// Whether all wait for this walk's chain.
    fn presses(&self) -> bool {
        let both = self.places.as_ref().zip(self.workers.as_ref());
        both.is_some_and(|(places, workers)| workers.all_wait_for(self.chain, places.jobs()))
    }

    /// An abstract definition was elaborated in place, in this time.
    pub(super) fn one_took(&mut self, time: Duration) {
        self.lately = (self.lately * 3 + time) / 4;
    }

    /// Whether `name` is that of a promised definition, of its symbol, or one under its name.
    fn holds(&self, name: &str) -> bool {
        let above = name.match_indices('.').map(|(at, _)| &name[..at]);
        above.chain([name]).any(|name| self.names.contains(name))
    }
}

impl Drop for Ahead {
    fn drop(&mut self) {
        if let (Some(places), Some(own)) = (&self.places, self.own) {
            places.give_back(own);
        }
    }
}

/// How many bodies wait at most.
const A_ROUND: usize = 512;

/// More stack, in bytes, than one level of a text's nesting takes.
const A_LEVEL: usize = 24 << 10;

/// An abstract definition with no hole: what cites it needs its statement alone. Not an axiom, a pattern or an instance (which later groups take up without citing it), nor one with a clause that did not scope.
fn may_be_promised(group: &Scoped) -> bool {
    use crate::elab::scan::{a_header_holds_a_hole, holds_a_hole};
    let ScopedKind::Function { ty, clauses, .. } = &group.kind else {
        return false;
    };
    let refused =
        |c: &crate::scope::Clause| matches!(group.ast.get(c.body), crate::ast::Tm::Refused(_));
    group.sealing.opaque
        && !group.sealing.axiom
        && !group.sealing.bundle
        && !group.sealing.pattern
        && !group.sealing.instance
        && !holds_a_hole(&group.ast, *ty, clauses)
        && !a_header_holds_a_hole(&group.ast, &group.modules)
        && !clauses.iter().any(refused)
}

/// The globals that the signature names, and the telescopes of the blocks around it.
fn named_by_the_statement(group: &Scoped) -> Vec<GlobalId> {
    use crate::ast::{Head, Tm};
    let ScopedKind::Function { ty, .. } = &group.kind else {
        unreachable!("a function's group");
    };
    let binders = group.modules.iter().flat_map(|block| &block.1);
    let mut todo: Vec<_> = binders.map(|b| b.ty).chain([*ty]).collect();
    let (mut parts, mut named) = (Vec::new(), Vec::new());
    while let Some(node) = todo.pop() {
        if let Tm::Head(head) | Tm::OpApp { op: head, .. } = group.ast.get(node)
            && let Head::Global(g, _) | Head::FromOutside(g) = head
        {
            named.push(*g);
            named.extend(head.passes().iter().flat_map(|it| it.rows().map(GlobalId)));
        }
        group.ast.children(node, &mut parts);
        todo.append(&mut parts);
    }
    named
}

impl Elaborating {
    fn runs_ahead(&self) -> bool {
        self.units.is_empty()
            && !(self.note_types || self.for_a_print || self.gather != Gather::Nothing)
            && self.whole_types.is_none()
            && self.block_uses.is_none()
            && self.table.numbers_by_place()
            && !self.ahead.verdict_is_wanted
            && self.ahead.a_helper_may_come()
    }

    fn will_promise(&self, group: &Scoped, declared: &Declared) -> bool {
        let stack = self.globals.limits().stack;
        !declared.ahead
            && self.ahead.resumed.is_none()
            && self.runs_ahead()
            && may_be_promised(group)
            // (a text that could nest as deep as the stack goes is to meet its end where one thread does)
            && (!stack.is_limited() || group.ast.len() < stack.bytes() / A_LEVEL)
    }

    /// Before a top-level group is looked at: the promises that it cannot go past are settled.
    pub(super) fn settle_what_it_needs(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        keyed: Option<&Keyed>,
    ) {
        self.ahead.looks_for_a_place();
        if self.ahead.waiting.is_empty() || !self.units.is_empty() {
            return;
        }
        self.ahead.is_helped = self.ahead.help_is_at_hand();
        let walked = keyed.is_none().then(|| self.key_of(tk, (group, None), &[]));
        let waits = |g: &GlobalId| self.ahead.of_row.contains_key(g);
        let needs = match (keyed.or(walked.as_ref()), &group.kind) {
            (Some(Ok((.., extent))), _) if self.will_promise(group, declared) => {
                (extent.unfolds.iter().chain(&named_by_the_statement(group))).any(waits)
            }
            (Some(Ok((_, cited, _))), ScopedKind::Function { .. } | ScopedKind::Open { .. }) => {
                cited.iter().any(waits)
            }
            // (every other kind settles first. Data types and records go into the kernel in several units, so a run of one cannot be undone)
            _ => true,
        };
        // (the note on a pattern goes by the row of the definition that it is spelled like)
        let mut spelled_like = declared.patterns_read.iter().flat_map(|p| &p.of_a_constant);
        let needs = needs || spelled_like.any(waits);
        // (a host can declare a name again, or one that a promised body will give to a helper)
        let kernel_name = |name| self.cx().kernel_name(tk.text(name));
        let mut names = group.declared_names().into_iter().map(kernel_name);
        let needs = needs || names.any(|name| self.ahead.holds(&name));
        let needs = needs || self.ahead.waiting.len() >= A_ROUND;
        self.table.promised_looks();
        if needs {
            self.settle(tk, scope);
        }
    }

    /// Where the group has a record that reads something promised, that is settled. Says whether it was.
    pub(super) fn settle_what_its_record_reads(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        key: crate::records::RecordKey,
    ) -> bool {
        let Some(record) = (self.pack.as_ref()).and_then(|pf| pf.pack.peek(&key)) else {
            return false;
        };
        let mut names = (record.reads.iter()).flat_map(|read| read.name.split(' '));
        let waits = self.ahead.resumed.is_none() && names.any(|name| self.ahead.holds(name));
        if waits {
            self.settle(tk, scope);
        }
        waits
    }

    /// Publishes the group by its statement, if it is one that may be. `None`: it is to be admitted in place, and what it cites is settled.
    #[expect(
        clippy::disallowed_methods,
        reason = "the rows that it hashes are the group's recorded reads; the name that it asks for is the group's own"
    )]
    pub(super) fn promise(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        keyed: &Option<Keyed>,
        record_use: Option<&RecordUse>,
    ) -> Option<Vec<(TokIx, GlobalId)>> {
        if matches!(keyed, Some(Err(_)))
            || matches!(record_use, Some(RecordUse::Installed { .. }))
            || !self.will_promise(group, declared)
        {
            return None;
        }
        let keyed = keyed.as_ref().and_then(|it| it.as_ref().ok());
        let began = Instant::now();
        let stand = self.table.stand();
        let place = self.table.place();
        let at = self.globals.terms().final_lengths()[0] as u32;
        let recorder = match keyed {
            Some(_) => crate::incr::Recorder::keeping_a_refusal(self.pack.is_some()),
            None => crate::incr::Recorder::default(),
        };
        let limits_alone = self.recorder.keeps_limits_alone();
        let recorder = recorder.of_limits_alone(limits_alone);
        let walked = (keyed.is_none()).then(|| self.key_of(tk, (group, None), &[]).ok());
        for &g in keyed.iter().filter(|_| !limits_alone).flat_map(|it| &it.1) {
            recorder.scope(
                self.table.stable_name(&self.globals, g),
                self.table.rhash(&self.globals, g),
            );
        }
        // (not recorded: a read of a name that the group itself gives is left out of records)
        let whole = self.cx().kernel_name(&group_name(tk, group));
        let holder = MadeSegment::Unfolding.below(&whole);
        let taken = self.table.name_taken(&self.globals, &holder);
        let mut looked = self.table.promised_looks();
        looked.extend(walked.flatten().into_iter().flat_map(|it| it.1));
        let outer = std::mem::replace(&mut self.recorder, crate::incr::Recorder::enabled());
        if self.loader.is_some() {
            self.table.begin_a_run();
        }
        self.table.watch_rows();
        let caught = self.caught.borrow().len();
        let entered = (!taken).then(|| {
            self.ahead.turn = Turn::Promising(None);
            *self.table.supposed() = Default::default();
            self.admit_group(tk, scope, group, declared)
        });
        let watched = [self.table.rows_watched(), self.table.rows_watched_aside()];
        (self.ahead.caught).extend(self.caught.borrow_mut().drain(caught..));
        self.table.end_the_run();
        self.recorder = outer;
        looked.extend(self.table.promised_looks());
        let Turn::Promising(Some(promised)) = std::mem::take(&mut self.ahead.turn) else {
            self.settle(tk, scope);
            return None;
        };
        let (promised, promise) = *promised;
        let entered = entered?.expect("a function's group");
        let row = entered[0].1;
        let items = [promised.symbol, promised.held, promised.constant];
        // (so that the promise is found by its name too)
        self.table.stable_name(&self.globals, row);
        self.table.promise(row, &items);
        let name = group_name(tk, group);
        let slots = [self.decls.len(), self.group_reads.len(), self.groups.len()];
        let ScopedKind::Function { name: tok, .. } = &group.kind else {
            unreachable!("a function's group");
        };
        let mut figs = Figures::default();
        figs.pending.kind = crate::report::DeclKind::Definition;
        (self.decls).push(figs.report(name.clone(), tk.span(*tok), Status::Admitted));
        self.group_reads
            .extend(keyed.map(|keyed| crate::incr::GroupRecord {
                name,
                key: keyed.0,
                admitted: true,
                felt_the_limit: false,
                installed: false,
                reads: Default::default(),
            }));
        self.groups.push(Vec::new());
        let ahead = &mut self.ahead;
        let cites = looked
            .iter()
            .filter_map(|g| ahead.of_row.get(g).copied())
            .collect();
        ahead.of_row.insert(row, ahead.bodies.len());
        (ahead.names).extend([whole, promised.symbols_name.clone()]);
        (ahead.promising, ahead.has_promised) = (ahead.promising + began.elapsed(), true);
        ahead.bodies.push(Body {
            group: group.clone(),
            stand,
            place,
            rebinds: declared.rebinds.clone(),
            promised,
            cites,
            refused: AtomicBool::new(false),
            clear_at: AtomicUsize::new(0),
            is_built: self.group_is_built,
            work: Mutex::new(Work::Owed(promise, Box::new(recorder))),
        });
        ahead.waiting.push(Waiting {
            declared: Declared {
                rebinds: declared.rebinds.clone(),
                binds: declared.binds.clone(),
                blocks_bind: declared.blocks_bind.clone(),
                patterns_read: declared.patterns_read.clone(),
                question_met: declared.question_met.clone(),
                ..Declared::default()
            },
            keyed: keyed.cloned(),
            record_use: record_use.cloned().unwrap_or(RecordUse::NotAsked),
            sealed_as: self.sealed_as.clone(),
            row,
            is_built: self.group_is_built,
            without_the_flag: (self.pack.as_ref()).and_then(|pf| pf.key_without_the_flag),
            at,
            slots,
            looked,
            watched,
        });
        Some(entered)
    }

    /// The symbol, the holder and the constant of `row`, each with its name and what its check took, stand in the one open group.
    #[expect(
        clippy::disallowed_methods,
        reason = "it reads what has just been admitted"
    )]
    pub(super) fn close_the_promise(
        &mut self,
        row: GlobalId,
        three: [(DefId, String, antt_terms::globals::TaskCost); 3],
    ) {
        let [
            (symbol, symbols_name, first),
            (held, holder, _),
            (constant, constants_name, last),
        ] = three;
        let took = [first, last];
        // (worked out now and kept, since the kernel hides a closed promise from the walk)
        self.table.stable_name(&self.globals, row);
        self.table.rhash(&self.globals, row);
        let number = self.globals.def(symbol).expect("just admitted").unfold_rank;
        let promise = (self.globals.promise()).expect("no other walk gives these names");
        let promised = Promised {
            symbol,
            symbols_name,
            holder,
            held,
            constant,
            constants_name,
