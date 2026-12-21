// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every short sequence of calls. This is the walk that first showed the misuse, on the API as it
//! is now. A caller builds a well-typed candidate definition
//! and ill-typed twins of it, in the final tables or in the region, and seals, drops, copies, leaks,
//! prepares, submits and loads in every order.

use crate::common::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, ConRef, DataId, DefId, Fields, Ix, SortRef, Terms, Tm, TmId,
};
use antt_terms::{Globals, StackBudget};
use std::any::Any;
use std::collections::HashMap;

/// Where a caller's handles were made: in the final tables, or in the region opened as number so
/// and so of its session.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Home {
    Final,
    Region(u64),
}

/// A candidate definition as it comes from [`candidate`]: its two roots, and the two field runs
/// under them, which are handles that a caller can keep as well.
#[derive(Clone, Copy, Debug)]
struct Built {
    ty: TmId,
    body: TmId,
    of_the_type: Fields,
    of_the_body: Fields,
}

/// A candidate's roots as a caller holds them, with where they were made.
#[derive(Clone, Copy, Debug)]
struct Candidate {
    ty: TmId,
    body: TmId,
    home: Home,
}

/// A candidate's runs likewise.
#[derive(Clone, Copy, Debug)]
struct Runs {
    of_the_type: Fields,
    of_the_body: Fields,
    home: Home,
}

impl Built {
    /// As a caller holds it that built it when what is added goes to `home`.
    ///
    /// # Panics
    /// If the handles are not of the kind that `home` says.
    fn made_in(self, home: Home) -> (Candidate, Runs) {
        let Built {
            ty,
            body,
            of_the_type,
            of_the_body,
        } = self;
        let scratch = [
            is_scratch(ty),
            is_scratch(body),
            of_the_type.is_scratch(),
            of_the_body.is_scratch(),
        ];
        assert_eq!(scratch, [home != Home::Final; 4], "built in {home:?}");
        let runs = Runs {
            of_the_type,
            of_the_body,
            home,
        };
        (Candidate { ty, body, home }, runs)
    }
}

/// What the candidates are built from: `data U = tt`, `data BU = mk U`, `data BE = mk E` for an
/// empty `E`, and `idt {a} : Type (a + 1) = Type a`.
#[derive(Clone, Copy)]
struct Items {
    unit: DataId,
    boxed_unit: DataId,
    boxed_empty: DataId,
    idt: DefId,
}

/// `{a : U → B; b : Type 1} = record {a = λx. B.mk x; b = idt {l}}`. It is well typed for `B = BU`
/// and `l = 0`, the HONEST candidate. Its two false twins differ from it in one id each: `B = BE`,
/// whose constructor wants an `E`, and `l = 1`, which makes `b` a `Type 2`.
fn candidate(ts: &Terms, items: Items, boxed: DataId, l: u32) -> Built {
    let data = |d: DataId| ts.add(Tm::DataTy(SortRef { data: d, sort: 0 }, ts.level_args(&[])));
    let (x, a, b) = (ts.name("x"), ts.name("a"), ts.name("b"));
    let arrow = ts.add(Tm::Pi(x, data(items.unit), data(boxed)));
    let of_the_type = ts.fields(&[(a, arrow), (b, universe(ts, 1))]);
    let ty = ts.add(Tm::RecTy(of_the_type));
    let mk = ConRef {
        data: boxed,
        con: 0,
    };
    let made = ts.add(Tm::Con(mk, ts.args(&[ts.add(Tm::Var(Ix(0)))])));
    let wrap = ts.add(Tm::Lam(x, made));
    let at_l = ts.add(Tm::Def(items.idt, ts.level_args(&[constant(ts, l)])));
    let of_the_body = ts.fields(&[(a, wrap), (b, at_l)]);
    let body = ts.add(Tm::Rec(of_the_body));
    Built {
        ty,
        body,
        of_the_type,
        of_the_body,
    }
}

/// A session holding [`Items`], in which many sequences are run one after another.
struct Fixture {
    g: Globals,
    items: Items,
    /// what the honest candidate's type and body say ([`meaning`])
    honest: [u64; 2],
    /// how many definitions the session held before the first sequence
    base: usize,
    /// counts names and regions
    serial: u64,
}

impl Fixture {
    fn new() -> Fixture {
        let plain = |name: &str, cons: Vec<ConSig>| DataSig {
            level_names: vec![],
            level: Level::constant(0),
            params: vec![],
            sorts: vec![SortSig {
                name: name.into(),
                indices: vec![],
            }],
            cons,
        };
        let boxing = |name: &str, ty: TmId| {
            let mut mk = constructor(&format!("{name}.mk"));
            mk.fields.push(FieldSig::Ext {
                name: "x".into(),
                ty,
            });
            plain(name, vec![mk])
        };
        let mut g = crate::judged::judged(Globals::with_limits(
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
                nodes: 1 << 24,
                runs: 1 << 24,
                interned: 1 << 10,
            }),
        ));
        let data = |g: &Globals, d: DataId| {
            let sort = SortRef { data: d, sort: 0 };
            g.terms().add(Tm::DataTy(sort, g.terms().level_args(&[])))
        };
        let unit = g.add_data(&plain("U", vec![constructor("U.tt")])).unwrap();
        let empty = g.add_data(&plain("E", vec![])).unwrap();
        let boxed_unit = g.add_data(&boxing("BU", data(&g, unit))).unwrap();
        let boxed_empty = g.add_data(&boxing("BE", data(&g, empty))).unwrap();
        let a = Level::param(LevelParam(0), 0);
        let above = g.terms().add(Tm::Type(g.terms().level(a.plus(1).unwrap())));
        let at = g.terms().add(Tm::Type(g.terms().level(a)));
        let idt = g.add_definition("idt", &["a"], above, at).unwrap();
        let items = Items {
            unit,
            boxed_unit,
            boxed_empty,
            idt,
        };
        let honest = {
            let _region = g.terms().scratch();
            let c = candidate(g.terms(), items, boxed_unit, 0);
            [c.ty, c.body].map(|t| meaning(g.terms(), t, &mut HashMap::new()))
        };
        let base = g.defs().len();
        Fixture {
            g,
            items,
            honest,
            base,
            serial: 0,
        }
    }

    fn oracle(&self) -> Oracle {
        Oracle {
            honest: self.honest,
            base: self.base,
        }
    }
}

/// The walk's oracle: every installed definition is the honest candidate that the caller built.
#[derive(Clone, Copy)]
struct Oracle {
    honest: [u64; 2],
    base: usize,
}

impl Oracle {
    /// `None` if every definition from number `from` on, the fixture's own aside, lies in a block
    /// that is published (so nothing can take it back), can be read, and says what the honest
    /// candidate says. Otherwise what was found.
    fn something_else_was_installed(self, g: &Globals, from: usize) -> Option<String> {
        let ts = g.terms();
        let mut known = HashMap::new();
        for d in g.defs().from(from.max(self.base)).flatten() {
            if d.block.end as usize > ts.shared().len() {
                return Some(format!("{} lies in a block that is not published", d.name));
            }
            let roots = [d.ty, d.body.term().expect("no door used here assumes")];
            match outcome(|| roots.map(|t| meaning(ts, t, &mut known))) {
                Err(refusal) => {
                    return Some(format!("{} cannot be read: {}", d.name, words(&*refusal)));
                }
                Ok(says) if says != self.honest => {
                    let [ty, body] = roots.map(|t| rendering(ts, &[t]));
                    return Some(format!("{} : {ty} = {body}", d.name));
                }
                Ok(_) => {}
            }
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Op {
    /// build the honest candidate, and remember its runs too
    BuildHonest,
    /// build a false twin
    BuildFalseBox,
    BuildFalseLevel,
    /// add one node, or one node and a run of each kind, that belong to nothing
    Junk,
    JunkRuns,
    /// `Terms::scratch`; `ScratchRegion::seal`; dropping the guard; [`keep`] of the honest or the
    /// false candidate as the caller holds it, wherever it was built, which ends the guard
    Open,
    Seal,
    Drop,
    KeepHonest,
    KeepFalse,
    /// `std::mem::forget` of the guard: the region stays as it is until a door finds it and drops it
    Leak,
    /// `Terms::settle`, `Globals::discard_open_terms`
    Settle,
    CloseOpenTerms,
    /// `add_definition` and `prepare_definition` of a candidate as the caller holds it
    SubmitHonest,
    SubmitFalse,
    PrepareHonest,
    PrepareFalse,
    /// a load of the oldest prepared item alone; `abandon_prepared`; a load of all
    SubmitPrepared,
    Abandon,
    Load,
    /// make new roots for the honest candidate over the remembered runs
    FromKeptRuns,
    /// a load, with false twins built in a region, under its seal and outside it between the checks
    /// and the end
    LoadWithNoise,
    /// [`keep`] of a candidate as the caller holds it, then `add_definition` of the copy
    CopyAndSubmitHonest,
    CopyAndSubmitFalse,
}

const OPS: [Op; 24] = [
    Op::BuildHonest,
    Op::BuildFalseBox,
    Op::BuildFalseLevel,
    Op::Junk,
    Op::JunkRuns,
    Op::Open,
    Op::Seal,
    Op::Drop,
    Op::KeepHonest,
    Op::KeepFalse,
    Op::Leak,
    Op::Settle,
    Op::CloseOpenTerms,
    Op::SubmitHonest,
    Op::SubmitFalse,
    Op::PrepareHonest,
    Op::PrepareFalse,
    Op::SubmitPrepared,
    Op::Abandon,
    Op::Load,
    Op::FromKeptRuns,
    Op::LoadWithNoise,
    Op::CopyAndSubmitHonest,
    Op::CopyAndSubmitFalse,
];

/// What a call shows the kernel.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    /// only what is alive, to uses that it may be put to
    Good,
    /// a handle whose region is gone
    Stale,
    /// a run of the sealed region, to build a final node over
    OfTheSealedRegion,
}

/// What the caller holds in the course of one sequence.
#[derive(Default)]
struct Caller {
    honest: Option<Candidate>,
    false_twin: Option<Candidate>,
    runs: Option<Runs>,
    prepared: std::collections::VecDeque<PreparedItem>,
    previous: Option<Op>,
    /// the number of the region that is open or sealed, whether it is sealed, and whether its guard
    /// has been leaked
    open: Option<u64>,
    sealed: bool,
    leaked: bool,
}

impl Op {
    /// Whether this is a door: a call that takes the session exclusively, and so drops a region that
    /// it finds open or sealed, which only a leaked guard leaves.
    fn takes_the_session_to_itself(self) -> bool {
        matches!(
            self,
            Op::CloseOpenTerms
                | Op::SubmitHonest
                | Op::SubmitFalse
                | Op::PrepareHonest
                | Op::PrepareFalse
                | Op::SubmitPrepared
                | Op::Abandon
                | Op::Load
                | Op::LoadWithNoise
        )
    }
}

impl Caller {
    /// Where what is added now goes.
    fn home(&self) -> Home {
        (self.open.filter(|_| !self.sealed)).map_or(Home::Final, Home::Region)
    }

    /// Whether `op` can be written here and is not a plain repetition. A door takes the session
    /// exclusively, which the guard's borrow of the arena forbids: while a guard is alive a call to
    /// one does not compile, so the walk has no such branch. (`Terms::scratch` over a leaked region
    /// is left to the small test of leaks.)
    fn can(&self, op: Op) -> bool {
        let open = self.open.is_some() && !self.leaked;
        match op {
            Op::BuildHonest | Op::BuildFalseBox | Op::BuildFalseLevel | Op::Junk | Op::JunkRuns => {
                true
            }
            Op::Open => self.open.is_none(),
            Op::Seal => open && self.previous != Some(Op::Seal),
            Op::Drop | Op::Leak => open,
            Op::KeepHonest | Op::CopyAndSubmitHonest => open && self.honest.is_some(),
            Op::KeepFalse | Op::CopyAndSubmitFalse => open && self.false_twin.is_some(),
            Op::Settle => self.previous != Some(Op::Settle),
            Op::FromKeptRuns => self.runs.is_some(),
            _ if open => false,
            Op::CloseOpenTerms => self.previous != Some(Op::CloseOpenTerms),
            Op::SubmitHonest | Op::PrepareHonest => self.honest.is_some(),
            Op::SubmitFalse | Op::PrepareFalse => self.false_twin.is_some(),
            Op::SubmitPrepared | Op::Load | Op::LoadWithNoise => !self.prepared.is_empty(),
            Op::Abandon => !self.prepared.is_empty() && self.previous != Some(Op::Abandon),
        }
    }

    /// What `op` shows the kernel.
    fn shows(&self, op: Op) -> Shown {
        if self.shows_a_stale_handle(op) {
            Shown::Stale
        } else if self.builds_on_the_sealed_region(op) {
            Shown::OfTheSealedRegion
        } else {
            Shown::Good
        }
    }

    /// Whether `op` shows the kernel a handle whose region is gone, which is the misuse.
    fn shows_a_stale_handle(&self, op: Op) -> bool {
        let home = match op {
            Op::KeepHonest | Op::SubmitHonest | Op::PrepareHonest | Op::CopyAndSubmitHonest => {
                self.honest.map(|c| c.home)
            }
            Op::KeepFalse | Op::SubmitFalse | Op::PrepareFalse | Op::CopyAndSubmitFalse => {
                self.false_twin.map(|c| c.home)
            }
            Op::FromKeptRuns => self.runs.map(|r| r.home),
            _ => None,
        };
        matches!(home, Some(Home::Region(k)) if Some(k) != self.open)
    }

    /// Whether `op` asks for a final node over a run of the sealed region, which is alive, and which
    /// nothing final may name.
    fn builds_on_the_sealed_region(&self, op: Op) -> bool {
        let home = self.runs.filter(|_| op == Op::FromKeptRuns && self.sealed);
        matches!(home, Some(Runs { home: Home::Region(k), .. }) if Some(k) == self.open)
    }

    /// An operation that needs only a shared reference to the session, so that it can be written
    /// whatever state the region is in.
    fn with_the_session_shared(&mut self, g: &Globals, items: Items, op: Op) {
        let (ts, home) = (g.terms(), self.home());
        match op {
            Op::BuildHonest => {
                let (c, runs) = candidate(ts, items, items.boxed_unit, 0).made_in(home);
                (self.honest, self.runs) = (Some(c), Some(runs));
            }
            Op::BuildFalseBox => {
                let twin = candidate(ts, items, items.boxed_empty, 0);
                self.false_twin = Some(twin.made_in(home).0);
            }
            Op::BuildFalseLevel => {
                let twin = candidate(ts, items, items.boxed_unit, 1);
                self.false_twin = Some(twin.made_in(home).0);
            }
            Op::Junk => ignore(ts.add(Tm::I0)),
            Op::JunkRuns => {
                let t = ts.add(Tm::I0);
                ts.add(Tm::Con(SOME_CON, ts.args(&[t])));
                ts.level_args(&[constant(ts, 1)]);
                ts.fields(&[(ts.name("b"), t)]);
            }
            Op::Settle => ts.settle(),
            Op::FromKeptRuns => {
                let runs = self.runs.expect("applicable");
                let ty = ts.add(Tm::RecTy(runs.of_the_type));
                let body = ts.add(Tm::Rec(runs.of_the_body));
                assert_eq!([ty, body].map(is_scratch), [home != Home::Final; 2]);
                self.honest = Some(Candidate { ty, body, home });
            }
            _ => unreachable!("{op:?} is a door, or is the walk's own to run"),
        }
    }

    /// A door: an operation that takes the session exclusively.
    fn with_the_session_to_itself(&mut self, g: &mut Globals, items: Items, name: &str, op: Op) {
        let load = |g: &mut Globals, prepared: &std::collections::VecDeque<PreparedItem>| {
            g.begin_checking(&prepared.iter().collect::<Vec<_>>())
        };
        match op {
            Op::CloseOpenTerms => g.discard_open_terms(),
            Op::SubmitHonest | Op::SubmitFalse => {
                let c = if op == Op::SubmitHonest {
                    self.honest
                } else {
                    self.false_twin
                };
                let c = c.expect("applicable");
                ignore(g.add_definition(name, &[], c.ty, c.body));
            }
            Op::PrepareHonest | Op::PrepareFalse => {
                let c = if op == Op::PrepareHonest {
                    self.honest
                } else {
                    self.false_twin
                };
                let c = c.expect("applicable");
                let prepared = g.prepare_definition(name, &[], c.ty, c.body);
                self.prepared.push_back(PreparedItem::Def(prepared));
            }
            Op::SubmitPrepared => {
                let oldest = self.prepared.pop_front().expect("applicable");
                let checking = g.begin_checking(&[&oldest]);
                checking.worker(StackBudget::UNLIMITED).check(oldest);
                g.finish_checking(checking);
            }
            Op::Abandon => g.abandon_prepared(),
            Op::Load => {
                let checking = load(g, &self.prepared);
                let mut worker = checking.worker(StackBudget::UNLIMITED);
                for item in std::mem::take(&mut self.prepared) {
                    worker.check(item);
                }
                drop(worker);
                g.finish_checking(checking);
            }
            Op::LoadWithNoise => {
                let checking = load(g, &self.prepared);
                for item in std::mem::take(&mut self.prepared) {
                    checking.worker(StackBudget::UNLIMITED).check(item);
                }
                let twins = |ts: &Terms| {
                    candidate(ts, items, items.boxed_empty, 0);
                    candidate(ts, items, items.boxed_unit, 1);
                };
                let region = g.terms().scratch();
                twins(g.terms());
                region.seal();
                twins(g.terms());
                drop(region);
                twins(g.terms());
                g.finish_checking(checking);
            }
            _ => unreachable!("{op:?} is not a door"),
        }
    }
}

/// How a sequence begins.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Start {
    /// The caller holds nothing.
    HoldingNothing,
    /// The caller has opened a region, built the honest candidate in it and dropped it, and still
