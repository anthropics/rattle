// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A long random walk against a model.

use crate::common::*;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, Args, DefId, Fields, Ix, LevelArgs, LevelId, Lit, LitId, Name, Terms, Tm, TmId,
};
use std::any::Any;
use std::collections::HashMap;
use std::fmt::Debug;

/// A small generator of its own, so that a seed means the same walk on every machine and toolchain.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 11) as usize % n
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}

/// Who made a thing: the driver in its final tables, the driver in its region number so and so, or
/// the task arena number so and so.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Maker {
    Final,
    Region(u64),
    Task(u64),
}

/// A handle of any kind as the model remembers it.
#[derive(Clone, Copy, Debug)]
struct Made<H> {
    handle: H,
    maker: Maker,
    /// for a final term or run, a length of its table at which it was in it
    end: usize,
}

/// An arena that a call is made on, and who is the maker of what it adds now.
#[derive(Clone, Copy)]
struct Seat<'a> {
    ts: &'a Terms,
    makes: Maker,
    /// for the driver under a seal, the region, which it still reads
    sealed: Option<Maker>,
    /// for a task's arena, how long the four final tables were when it was opened
    snapshot: Option<[usize; 4]>,
}

/// A task's arena, its number, and how long it saw the four final tables to be when it was opened.
struct Task {
    number: u64,
    arena: Terms,
    snapshot: [usize; 4],
}

/// The places of the four tables in `Terms::final_lengths`.
const NODES: usize = 0;
const FIELDS: usize = 1;
const LEVEL_ARGS: usize = 2;
const ARGS: usize = 3;

impl<'a> Seat<'a> {
    fn driver(ts: &'a Terms, makes: Maker) -> Seat<'a> {
        Seat {
            ts,
            makes,
            sealed: None,
            snapshot: None,
        }
    }

    /// The driver's seat while `region` is sealed: what it adds is final.
    fn under_the_seal(ts: &'a Terms, region: Maker) -> Seat<'a> {
        Seat {
            sealed: Some(region),
            ..Seat::driver(ts, Maker::Final)
        }
    }

    /// The seat of a task's arena, whose snapshot must not have moved.
    fn of(task: &'a Task) -> Seat<'a> {
        assert_eq!(task.arena.final_lengths(), task.snapshot);
        Seat {
            ts: &task.arena,
            makes: Maker::Task(task.number),
            sealed: None,
            snapshot: Some(task.snapshot),
        }
    }

    /// The model's rule. Whether the arena in this seat holds the thing: a scratch thing if the
    /// arena made it and has not dropped it; a final thing always in the driver, and in a task's
    /// arena if it lay within the snapshot of its `table`. (`None`: a name or a level that was
    /// published before the first task's arena was opened.) What an arena holds it reads, and may
    /// build on. Under a seal the driver does not hold what is in the region: it adds final things,
    /// which name final things only.
    fn holds<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
        match (made.maker, self.makes, table) {
            (Maker::Final, Maker::Task(_), Some(table)) => {
                made.end <= self.snapshot.expect("a task's arena has one")[table]
            }
            (Maker::Final, ..) => true,
            (scratch, makes, _) => scratch == makes,
        }
    }

    /// Whether the arena in this seat reads the thing: what it holds, and under a seal the region.
    fn reads<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
        self.holds(made, table) || self.sealed == Some(made.maker)
    }

    /// [`Seat::holds`] for a run to build a node over. An EMPTY scratch run names nothing, so it is
    /// never stale: whoever made it, any node that is itself scratch may be built over it.
    fn holds_run<R>(&self, run: &Made<R>, table: usize, empty: bool) -> bool {
        if empty && run.maker != Maker::Final {
            self.makes != Maker::Final
        } else {
            self.holds(run, Some(table))
        }
    }

    fn made<H>(&self, handle: H, table: usize) -> Made<H> {
        Made {
            handle,
            maker: self.makes,
            end: self.ts.final_lengths()[table],
        }
    }
}

struct TermMade {
    made: Made<TmId>,
    node: Tm,
    /// how deep the term is, which the walk bounds
    depth: u32,
}

/// A run, and what was put in it.
type RunMade<Run, Entry> = (Made<Run>, Vec<Entry>);

/// A run of any of the three kinds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Run {
    Fields(Fields),
    LevelArgs(LevelArgs),
    Args(Args),
}

impl Run {
    /// The run that a node names, if its form names one.
    fn of(node: Tm) -> Option<Run> {
        match table_of(node) {
            "OVER_FIELDS" | "OVER_LEVELS" | "OVER_ARGS" => {}
            _ => return None,
        }
        Some(match node {
            Tm::RecTy(r) | Tm::Rec(r) => Run::Fields(r),
            Tm::Def(_, r)
            | Tm::DataTy(_, r)
            | Tm::Elim(_, r)
            | Tm::PathCon(_, r)
            | Tm::RecordTy(_, r) => Run::LevelArgs(r),
            Tm::Con(_, r)
            | Tm::ExtApp(r)
            | Tm::Sys(r)
            | Tm::TCoe(r)
            | Tm::Spec(r)
            | Tm::HCom(r)
            | Tm::VIn(r)
            | Tm::VProj(r)
            | Tm::Box(r)
            | Tm::Cap(r) => Run::Args(r),
            _ => unreachable!("{node:?} is in none of the three tables"),
        })
    }

    fn is_scratch(self) -> bool {
        match self {
            Run::Fields(r) => r.is_scratch(),
            Run::LevelArgs(r) => r.is_scratch(),
            Run::Args(r) => r.is_scratch(),
        }
    }

    /// The place of its table in `Terms::final_lengths`, and how many entries it has.
    fn table_and_len(self) -> (usize, usize) {
        match self {
            Run::Fields(r) => (FIELDS, r.len()),
            Run::LevelArgs(r) => (LEVEL_ARGS, r.len()),
            Run::Args(r) => (ARGS, r.len()),
        }
    }
}

/// Everything that any arena of the session has handed the caller, and what it was handed for.
#[derive(Default)]
struct Model {
    seed: u64,
    calls: u64,
    refusals: u64,
    /// how often each kind of call was answered, and how often refused
    seen: std::collections::BTreeMap<String, [u64; 2]>,
    /// how many definitions the door admitted as they were built, and how many as copies of what
    /// was built in a region
    admitted: [u64; 2],
    serial: u64,
    terms: Vec<TermMade>,
    place: HashMap<TmId, usize>,
    /// the places in `terms` of each maker's terms, in the order they were issued
    of: HashMap<Maker, Vec<usize>>,
    args: Vec<RunMade<Args, TmId>>,
    fields: Vec<RunMade<Fields, (Name, TmId)>>,
    level_args: Vec<RunMade<LevelArgs, LevelId>>,
    /// all of these that are not empty, and those that are final
    runs_issued: std::collections::HashSet<Run>,
    final_runs: std::collections::HashSet<Run>,
    names: Vec<(Made<Name>, String)>,
    levels: Vec<(Made<LevelId>, Level)>,
    lits: Vec<(Made<LitId>, Lit)>,
    /// the place, in the three lists, of what each task's arena minted
    minted: HashMap<Maker, usize>,
}

const DEEPEST: u32 = 10;

impl Model {
    /// Holds one call against the rule: a call that shows the arena only what it holds must answer,
    /// and the answer comes back; any other must be refused in words.
    #[track_caller]
    fn call<R: Debug>(
        &mut self,
        what: &str,
        seat: Seat,
        allowed: bool,
        call: impl FnOnce() -> R,
    ) -> Option<R> {
        self.judge(what, seat.makes, allowed, outcome(call))
    }

    /// [`Model::call`] for a call that has been made, on the arena that makes `makes`.
    #[track_caller]
    fn judge<R: Debug>(
        &mut self,
        what: &str,
        makes: Maker,
        allowed: bool,
        result: Result<R, Box<dyn Any + Send>>,
    ) -> Option<R> {
        self.calls += 1;
        if !self.seen.contains_key(what) {
            self.seen.insert(what.to_string(), [0, 0]);
        }
        self.seen.get_mut(what).expect("just entered")[usize::from(!allowed)] += 1;
        let here = |model: &Model| {
            format!(
                "seed {}, call {}, {what} in the arena that makes {makes:?}",
                model.seed, model.calls
            )
        };
        match (allowed, result) {
            (true, Ok(answer)) => Some(answer),
            (false, Err(refusal)) => {
                let said = words(&*refusal);
                assert!(
                    says_the_handle_names_nothing(&said),
                    "{}: refused, but in these words: {said}",
                    here(self)
                );
                self.refusals += 1;
                None
            }
            (true, Err(refusal)) => panic!(
                "{}: everything shown was alive there, and it was refused: {}",
                here(self),
                words(&*refusal)
            ),
            (false, Ok(answer)) => panic!(
                "{}: something shown names nothing there, and it answered {answer:?}",
                here(self)
            ),
        }
    }

    /// Enters a term that an arena has just issued. No handle is issued twice.
    fn enter(&mut self, seat: Seat, t: TmId, node: Tm, depth: u32) {
        assert_eq!(
            is_scratch(t),
            seat.makes != Maker::Final,
            "{t:?} from {:?}",
            seat.makes
        );
        let again = self.place.insert(t, self.terms.len());
        assert_eq!(
            again, None,
            "seed {}, call {}: {t:?} was issued twice",
            self.seed, self.calls
        );
        self.of
            .entry(seat.makes)
            .or_default()
            .push(self.terms.len());
        self.terms.push(TermMade {
            made: seat.made(t, NODES),
            node,
            depth,
        });
    }

    /// Enters a run that an arena has just issued. No run but an empty one is issued twice.
    fn enter_run(&mut self, seat: Seat, run: Run) {
        assert_eq!(
            run.is_scratch(),
            seat.makes != Maker::Final,
            "{run:?} from {:?}",
            seat.makes
        );
        let again = run.table_and_len().1 > 0 && !self.runs_issued.insert(run);
        assert!(
            !again,
            "seed {}, call {}: {run:?} was issued twice",
            self.seed, self.calls
        );
        if seat.makes == Maker::Final {
            self.final_runs.insert(run);
        }
    }

    /// Enters a name, a level and a literal that `maker` has interned for values that are new to
    /// the session, at one place in the three lists. No id is issued twice.
    fn mints(
        &mut self,
        maker: Maker,
        name: (Name, String),
        level: (LevelId, Level),
        lit: (LitId, Lit),
    ) {
        let again = self.names.iter().any(|n| n.0.handle == name.0)
            || self.levels.iter().any(|l| l.0.handle == level.0)
            || self.lits.iter().any(|l| l.0.handle == lit.0);
        assert!(
            !again,
            "seed {}: {maker:?} was issued an id again",
            self.seed
        );
        if maker != Maker::Final {
            self.minted.insert(maker, self.names.len());
        }
        fn made<H>(handle: H, maker: Maker) -> Made<H> {
            let end = 0;
            Made { handle, maker, end }
        }
        self.names.push((made(name.0, maker), name.1));
        self.levels.push((made(level.0, maker), level.1));
        self.lits.push((made(lit.0, maker), lit.1));
    }

    /// Enters a term that the kernel itself has handed the caller, if the caller did not have it:
    /// from now on it must read as it does now. (As deep as a term may be, so that nothing is built
    /// on it: the model does not know what it names.)
    fn handed(&mut self, ts: &Terms, makes: Maker, t: Option<TmId>) {
        if let Some(t) = t.filter(|t| !self.place.contains_key(t)) {
            self.enter(Seat::driver(ts, makes), t, ts.get(t), DEEPEST);
        }
    }

    /// Adds a universe to the driver's arena.
    fn universe(&mut self, rng: &mut Rng, g: &Globals, makes: Maker) {
        let node = Tm::Type(self.levels[rng.below(3)].0.handle);
        let t = g.terms().add(node);
        self.enter(Seat::driver(g.terms(), makes), t, node, 1);
        self.calls += 1;
    }

    /// A term: one time in six any that was ever issued, otherwise one that the seat reads. Lately
    /// issued ones come more often.
    fn some_term(&self, rng: &mut Rng, seat: Seat) -> usize {
        let lately = |rng: &mut Rng, n: usize| {
            if rng.one_in(2) {
                n - 1 - rng.below(n.min(48))
            } else {
                rng.below(n)
            }
        };
        if rng.one_in(6) {
            return lately(rng, self.terms.len());
        }
        let nothing = Vec::new();
        let finals = &self.of[&Maker::Final];
        let seen = finals.partition_point(|&k| seat.holds(&self.terms[k].made, Some(NODES)));
        let scratch = seat.sealed.unwrap_or(seat.makes);
        let own = (self.of.get(&scratch))
            .filter(|_| scratch != Maker::Final)
            .unwrap_or(&nothing);
        match (own.len(), seen) {
            (0, 0) => lately(rng, self.terms.len()),
            (n, seen) if seen == 0 || (n > 0 && rng.one_in(2)) => own[lately(rng, n)],
            (_, seen) => finals[lately(rng, seen)],
        }
    }

    /// The place of a name in `names` and of a level in `levels`: one time in six any, otherwise
    /// one that the seat holds, which is one of the three published at the start or the one that
    /// its own arena minted.
    fn some_interned(&self, rng: &mut Rng, seat: Seat) -> usize {
        match self.minted.get(&seat.makes) {
            _ if rng.one_in(6) => rng.below(self.names.len()),
            Some(&own) if rng.one_in(2) => own,
            _ => rng.below(3),
        }
    }

    fn holds_term(&self, seat: Seat, t: TmId) -> bool {
        seat.holds(&self.terms[self.place[&t]].made, Some(NODES))
    }

    fn depth(&self, ts: &[TmId]) -> u32 {
        ts.iter()
            .map(|t| self.terms[self.place[t]].depth)
            .max()
            .unwrap_or(0)
    }

    /// One call on `seat`, drawn at random: a read or a use of handles drawn from everything ever
    /// issued.
    fn act(&mut self, rng: &mut Rng, seat: Seat) {
        let ts = seat.ts;
        let some_terms = |model: &Model, rng: &mut Rng, n: usize| -> Vec<TmId> {
            (0..n)
                .map(|_| model.terms[model.some_term(rng, seat)].made.handle)
                .collect()
        };
        match rng.below(20) {
            // read a term
            0..=5 => {
                let known = &self.terms[self.some_term(rng, seat)];
                let (t, node, allowed) = (
                    known.made.handle,
                    known.node,
                    seat.reads(&known.made, Some(NODES)),
                );
                let read = self.call("get", seat, allowed, || ts.get(t));
                self.agrees(read, node);
            }
            // add a leaf
            6 => {
                let k = self.some_interned(rng, seat);
                let (level, lit) = (self.levels[k].0, self.lits[k].0);
                let (node, allowed) = [
                    (Tm::I0, true),
                    (Tm::Var(Ix(rng.below(3) as u32)), true),
                    (Tm::Type(level.handle), seat.holds(&level, None)),
                    (Tm::Lit(lit.handle), seat.holds(&lit, None)),
                ][rng.below(4)];
                if let Some(t) = self.call("add of a leaf", seat, allowed, || ts.add(node)) {
                    self.enter(seat, t, node, 1);
                }
            }
            // add a node that names terms directly
            7..=11 => {
                let (form, n, node) = DIRECT[rng.below(DIRECT.len())];
                let children = some_terms(self, rng, n);
                let (name, _) = self.names[self.some_interned(rng, seat)].clone();
                // (the first name is held everywhere, so it is no matter whether the form names it)
                let names_it =
                    node(name.handle, &children) != node(self.names[0].0.handle, &children);
                let depth = 1 + self.depth(&children);
                if depth > DEEPEST {
                    return;
                }
                let allowed = children.iter().all(|&c| self.holds_term(seat, c))
                    && (!names_it || seat.holds(&name, None));
                let node = node(name.handle, &children);
                if let Some(t) =
                    self.call(&format!("add of {form}"), seat, allowed, || ts.add(node))
                {
                    self.enter(seat, t, node, depth);
                }
            }
            // make a run
            12..=14 => {
                let n = rng.below(5);
                let terms = some_terms(self, rng, n);
                let held = terms.iter().all(|&t| self.holds_term(seat, t));
                match rng.below(3) {
                    0 => {
                        if let Some(run) = self.call("args", seat, held, || ts.args(&terms)) {
                            self.args.push((seat.made(run, ARGS), terms));
                            self.enter_run(seat, Run::Args(run));
