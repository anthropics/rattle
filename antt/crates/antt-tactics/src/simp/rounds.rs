// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rounds, passes of three rounds, and the wider means that follow when a pass rewrites nothing.

pub use super::loops::Endless;

use super::apply::{Applies, Instance, Place};
use super::loops::Watch;
use super::places::{Again, Over};
use super::{Told, add_new, once};
use crate::matcher::Costly;
use crate::no::{Part, Res};
use crate::rules::{Marks, Round, Rules};
use crate::tc::Tc;
use crate::walk::{IN_THE_CASES, Way};
use antt_values::{Cx, Level, Machine, Node, Sort, Tm, Val};

/// The reading and wishes of the rewriting in progress. A side condition sets the outer one aside and begins with a new one.
#[derive(Default)]
pub struct Rounds {
    /// the context of the type that the round rewrites, with the round's dimension if it goes by paths
    pub root: Option<Cx>,
    /// The reading under binders is on; it was wanted while it was off. The search for a side condition goes by these too.
    pub second: bool,
    pub left_open: bool,
    /// the equation whose arguments are being filled
    pub trying: Option<usize>,
    /// how many rounds are paused around these
    pub(super) depth: u32,
    /// the wider means that are on, and those that were wanted
    pub(super) on: Means,
    pub(super) wanted: Means,
    /// something has fitted by η since the last rewrite
    pub(super) met_eta: bool,
    /// the equations that [`Rounds::may_differ`] has named since the last rewrite, and whether it has named all
    differ: (Vec<usize>, bool),
    /// only those are tried, since the others have just been tried at the same places
    only_those: bool,
    /// the equations that fit by η only before the first rewrite, and whether at one place alone
    eta_first: (Vec<usize>, bool),
    /// by the call's own rounds
    rewritten: bool,
    /// whether function parts are wanted is of interest also after a rewrite
    parts_matter: bool,
}

/// The means after the reading under binders, in their order. Cases, calls as they compute and calls as written are the *late stages*.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub(super) struct Means {
    /// functions that are applied further are places
    pub parts: bool,
    /// the cases of stuck eliminators are entered
    pub cases: bool,
    /// an applied variable of a lemma fits
    pub applied: bool,
    /// calls are read as they compute
    pub computed: bool,
    /// calls are read as they are written
    pub held: bool,
}

impl Means {
    fn or(self, other: Means) -> Means {
        Means {
            parts: self.parts || other.parts,
            cases: self.cases || other.cases,
            applied: self.applied || other.applied,
            computed: self.computed || other.computed,
            held: self.held || other.held,
        }
    }
}

impl Rounds {
    /// The reading under binders is to try this equation again; `None`: all of them.
    pub fn may_differ(&mut self, equation: Option<usize>) {
        add_new(&mut self.differ.0, equation);
        self.differ.1 |= equation.is_none();
    }

    pub(super) fn tries(&self, n: usize) -> bool {
        !self.only_those || self.differ.1 || self.differ.0.contains(&n)
    }

    /// It is to be found out whether function parts are wanted.
    pub(super) fn asks_for_parts(&self) -> bool {
        !self.wanted.parts && (self.parts_matter || !self.rewritten)
    }

    /// `first`: the round has rewritten no other place yet.
    pub(super) fn holds_eta_back(&self, n: usize, first: bool) -> bool {
        (self.rewritten || self.eta_first.1 && !first) && self.eta_first.0.contains(&n)
    }

    /// After a round that has rewritten something, the plain places come first again.
    fn anew(&mut self) {
        (self.second, self.left_open, self.only_those) = (false, false, false);
        (self.on.parts, self.met_eta) = (false, false);
        self.rewritten |= self.depth == 0;
        self.differ = Default::default();
    }
}

/// One instance that a round has put, with where it stands.
pub struct Fired {
    pub equation: usize,
    pub at: Place,
    pub way: Way,
    /// of an ↔ step: the place around it, by its number among the ways of the round; past their end if there is none
    pub around: usize,
    pub by: Instance,
    /// Of a step by a path: the term that stands at the place in the line, and what replaces it in the goal that is left.
    pub put: Tm,
    pub end: Tm,
}

/// A round that stands: what carries a term across it, and the type that it leaves.
#[derive(Clone)]
pub struct Turn {
    by: Evidence,
    left: Val,
}

#[derive(Clone, Copy)]
enum Evidence {
    /// A line of types under its dimension. What stood is at 0, or, `back`, at 1.
    Line {
        line: Tm,
        back: bool,
    },
    Map(Tm),
}

/// A round that is ill typed.
#[derive(Clone)]
pub struct Refused {
    /// the equations of the round, each once
    pub by: Vec<usize>,
    /// it is one of ↔ steps
    pub a_function: bool,
    /// a `Part::Kernel`, for the fields `refusal` and `line`
    pub kernel: Part,
}

/// Why rounds ended before they came to rest.
pub enum Short {
    Refused(Refused),
    Endless(Endless),
    /// `Rules::most_rounds` are made, and another would rewrite
    Rounds,
}

/// At rest: the rounds that stand, in their order, and what the last one leaves.
pub type Came = Result<(Vec<Turn>, Val), Short>;

/// What an attempt of the call asks of its rounds.
#[derive(Default)]
pub(super) struct Plan {
    /// `at h`: the evidence leads from what stood to what is left
    pub forward: bool,
    /// a bare `simp L`, which serves only if the constant path closes what is left
    pub closes: bool,
    /// function parts follow the reading under binders
    pub parts: bool,
    /// the late stages may follow, with or without that of the cases
    pub late: bool,
    pub skips_cases: bool,
    /// as `walk::How` has it
    pub not_inside: Option<u64>,
    /// the count of steps past which rounds that are a try give up
    pub a_try_until: u64,
    /// calls are read as they are written from the start
    pub held: bool,
    /// these fit by η only before the first rewrite, and at the first place of such a round
    pub alone: Vec<usize>,
    /// what `tc.doing` calls the type
    pub whole: &'static str,
}

impl Plan {
    /// A look-up has been left out for `not_inside`. Then no late stage begins.
    fn is_a_try(&self, tc: &Tc) -> bool {
        self.not_inside.is_some() && tc.matcher.lacked > 0
    }
}

/// What the call learns of its rounds besides what they came to.
#[derive(Default)]
pub(super) struct Seen {
    /// the means that were wanted at the last rest; function parts, at any rest
    pub wanted: Means,
    /// the late stage that was stopped and undone
    pub stopped: Means,
    /// the equations for whose fits by η the rounds were begun again
    pub begun_again_for_eta: Vec<usize>,
    /// the calls as written gave a rewrite
    pub kept_the_calls: bool,
    /// under `Plan::closes`, if something was rewritten: the constant path for what is left
    pub closed: Option<Tm>,
}

/// The steps that a round costs besides its work, so that a share of steps bounds the number of rounds.
const A_TURN: u64 = 80;
/// How often the stage of computed calls begins anew. What it has computed is kept, so it may get further each time.
const AGAIN: u32 = 3;

/// The means that may follow at rest.
struct May {
    second: bool,
    iff: bool,
    wider: Means,
}

/// One rewriting under way.
#[derive(Clone)]
struct Run {
    turns: Vec<Turn>,
    goal: Val,
    watch: Watch,
    /// the last round's line, if it went by paths
    written: Option<(Over, Tm)>,
    /// for each kind of round, the reading in which it has found nothing in `goal`, and what it wanted
    rested: [Option<((bool, bool, Means), Means)>; 3],
    /// a round was refused at all its places
    refused: bool,
    /// the equations that were applied by η and are not held back; whether the steps for η have been granted a second time
    by_eta: (Vec<usize>, bool),
    /// the constant path for `goal`, if that was asked
    closed: Option<Option<Tm>>,
}

/// All that is put back if what follows is undone. The note on what is open, which is made once a call, stays.
struct Stood {
    run: Run,
    marks: Marks,
    told: Told,
    cut: Vec<(bool, Option<usize>)>,
    on: Means,
    wanted: Means,
}

/// The late stages of a rewriting.
#[derive(Default)]
struct Late {
    /// `give_up_at` outside them
    outer: u64,
    /// what stood before the first
    before: Option<Stood>,
    /// the one in progress, and how many turns stood when it began
    stage: Means,
    begun: Option<usize>,
    /// how often the stage of computed calls has begun
    computed: u32,
}

impl Late {
    fn within(outer: u64) -> Late {
        Late {
            outer,
            ..Late::default()
        }
    }
}

/// What a round or a pass came to.
enum Went {
    Rest,
    On,
    Short(Short),
    /// the rounds are to begin again, with these held back
    ByEta(Vec<usize>),
}

/// What a round rewrites, before it stands.
struct Made {
    by: Evidence,
    left: Val,
    fired: Vec<Fired>,
    ways: Vec<(Way, usize)>,
    written: Option<(Over, Tm)>,
}

impl Run {
    fn over(goal: Val) -> Run {
        Run {
            turns: Vec::new(),
            goal,
            watch: Watch::default(),
            written: None,
            rested: [None; 3],
            refused: false,
            by_eta: Default::default(),
            closed: None,
        }
    }

    fn closes(&mut self, tc: &mut Tc, cx: Cx) -> bool {
        let goal = self.goal;
        (self.closed.get_or_insert_with(|| tc.refl(cx, goal))).is_some()
    }
}

impl Rules {
    /// The call's own rounds over the type `ty` of `cx`.
    pub(super) fn rounds(&mut self, tc: &mut Tc, it: (Cx, Val), plan: &Plan) -> Res<(Came, Seen)> {
        let may = May {
            second: true,
            iff: true,
            wider: Means {
                parts: plan.parts,
                cases: plan.late && !plan.skips_cases,
                applied: false,
                computed: plan.late,
                held: plan.late,
            },
        };
        (self.kept.places, self.kept.overrun) = Default::default();
        self.rounds = Rounds {
            eta_first: (plan.alone.clone(), !plan.alone.is_empty()),
            parts_matter: plan.closes || plan.parts || tc.seeks_advice(),
            ..Rounds::default()
        };
        (self.rounds.on.held, self.rounds.second) = (plan.held, plan.held);
        self.run(tc, it, plan, &may)
    }

    /// Rounds by paths over `ty`, for a side condition or for `search`. The rounds around them learn which means were wanted.
    pub fn rounds_of_their_own(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Res<Came> {
        tc.m.meter.probe();
        let outer = std::mem::take(&mut self.rounds);
        let may = May {
            second: match self.rewrites {
                true => self.late.as_ref().is_none_or(|it| it.on),
                false => outer.second,
            },
            iff: false,
            wider: Means {
                parts: !self.rewrites && outer.on.parts,
                computed: !self.rewrites && outer.on.computed,
                held: self.rewrites,
                ..Means::default()
            },
        };
        let plan = Plan {
            closes: !self.rewrites,
            whole: "the goal",
            ..Plan::default()
        };
        self.rounds.depth = outer.depth + 1;
        (self.rounds.eta_first, self.rounds.rewritten) = (outer.eta_first.clone(), outer.rewritten);
        self.rounds.parts_matter = outer.parts_matter || !outer.rewritten;
        let (doing, give_up_at) = (tc.doing.clone(), self.give_up_at);
        let came = self.run(tc, (cx, ty), &plan, &may);
        (tc.doing, self.give_up_at) = (doing, give_up_at);
        let inner = std::mem::replace(&mut self.rounds, outer);
        if inner.left_open && !may.second {
            if self.rewrites {
                self.reads_late();
            }
            self.rounds.left_open = true;
            self.rounds.may_differ(self.rounds.trying);
        }
        self.rounds.wanted.parts |= inner.wanted.parts;
        self.rounds.wanted.computed |= inner.wanted.computed;
        Ok(came?.0)
    }

    fn stood(&self, run: &Run) -> Stood {
        Stood {
            run: run.clone(),
            marks: self.marks(),
            told: self.told.clone(),
            cut: self.cut.clone(),
            on: self.rounds.on,
            wanted: self.rounds.wanted,
        }
    }

    fn back_to(&mut self, it: Stood) -> Run {
        self.put_marks(it.marks);
        (self.told, self.cut) = (it.told, it.cut);
        self.rounds.anew();
        (self.rounds.on, self.rounds.wanted) = (it.on, it.wanted);
        self.rounds.rewritten &= self.rounds.depth > 0 || !it.run.turns.is_empty();
        it.run
    }

    /// Passes, until one rewrites nothing and no further means is due.
    fn run(
        &mut self,
        tc: &mut Tc,
        (cx, ty): (Cx, Val),
        plan: &Plan,
        may: &May,
    ) -> Res<(Came, Seen)> {
        let (mut run, mut seen) = (Run::over(ty), Seen::default());
        let (top, outer) = (self.rounds.depth == 0, self.give_up_at);
        seen.begun_again_for_eta.clone_from(&plan.alone);
        if top {
            self.tells_what_it_does(tc, plan.whole, 0, &[]);
        }
