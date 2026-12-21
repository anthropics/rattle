// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What waits, and what wakes it: problems, the runs that they guard, stand-ins, trials and the horizon.

use crate::unify::{self, Asked, Compared, Problem};
use crate::{Cx, El, Out, Res};
#[cfg(antt_second_reading)]
use antt_matches::flip::{Flip, turn};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, Blocked, CannotInfer, LevelOrigin, Why};
use antt_tree::made::Doing;
use antt_tree::syntax::TmId;
use antt_tree::{Finding, Place};
use antt_values::{At, BlankId, FIRST_BLANK, Frozen, Level, Map, News, Node, Open, Set, Tm, Val};
use std::collections::VecDeque;
use std::mem::{replace, take};

mod horizon;
pub use horizon::{Because, Ending, Ends, Mark, Trial};

/// What a problem waits for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum On {
    Blank(BlankId),
    /// a level blank, by its parameter
    Level(u32),
}

impl On {
    fn opening(self) -> Result<BlankId, u32> {
        match self {
            On::Blank(b) => Ok(b),
            On::Level(p) => Err(p),
        }
    }
}

/// What a comparison may do with a blank.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// solve, prune or split it
    Free,
    Hole,
    /// it stands for a term whose check waits
    StandIn,
    /// an omitted `⦃x⦄`: solve it whole
    Instance,
    /// it is older than the trial in progress
    Frozen,
    /// a trial that was dropped left it open
    Dropped,
    /// an unknown of a test of the unifier's: never solved, never reported
    Unknown,
}

/// How far the work on what waits has gone. Each stage allows what the earlier ones do. All that a stage solves is forced.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Stage {
    /// while the text is read
    Walk,
    /// pairs that were parked for an open level or beneath an unfolding go on; records are split; normal forms are read
    Horizon,
    /// blanks at a type with one element
    One,
    /// the rule under an eliminator
    Invert,
    /// pruned types read again, and repeated variables
    Last,
}

const STAGES: [Stage; 4] = [Stage::Horizon, Stage::One, Stage::Invert, Stage::Last];

type Words = std::rc::Rc<dyn Fn(&mut El<'_, '_>, Why) -> Finding>;
/// All that is open in what a term goes by, and whether it can work on its text now.
pub type Sees = std::rc::Rc<dyn Fn(&mut El<'_, '_>) -> (Vec<On>, bool)>;
type Asks = Box<dyn Fn(&mut El<'_, '_>) -> Option<On>>;

/// How a comparison is told if it fails after it has waited.
#[derive(Clone)]
pub enum Late {
    Types,
    /// of a term's type and its goal
    Result,
    Boundary,
    /// in its maker's words
    Says(Words),
}

/// Where a comparison was asked.
#[derive(Clone)]
pub struct Site {
    pub cx: Cx,
    pub at: Place,
    pub late: Late,
    /// the face on which the rule asks, beyond those of the context
    pub face: Val,
}

impl Site {
    pub fn new(cx: Cx, at: Place, late: Late) -> Site {
        let face = Val::TOP;
        Site { cx, at, late, face }
    }
}

/// When a term that waits is taken up.
pub enum Until {
    /// the head form of this value or type is not stuck on a blank
    Head(Val),
    Solved(On),
    /// its maker finds nothing more to wait for
    Asked(Asks),
}

/// What a term that waits is told when it is taken up.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// what it waited for has come
    Ready,
    /// Nothing else can decide it: it says its last word, or refuses. It does not wait again for the same thing.
    Last,
}

/// The last word of a term that waits. The lesser is heard first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Speaks {
    /// it says what the open type must be, as a tuple pattern does
    OfItsType,
    /// it waits by choice, and is read as things stand
    AsThingsStand,
    /// a call, whose last term or result may decide what it waits for
    ByItsMatch,
    /// the same, with an equation in which something is open
    ByAnOpenEquation,
    /// a call that can pass over what it waits for
    ByWhatIsKnown,
    /// a call that cannot work on its text as it is
    AfterItsText,
    Refuses,
    /// it refuses after the checks for which it may wait
    RefusesLast,
    /// the same, at the end of a text alone
    WhenAllHasEnded,
    /// it has none: what it waits for is told as open
    Never,
}

/// None: the blank has been left to another wait.
type Go = Box<dyn FnOnce(&mut El<'_, '_>, When) -> Res<Option<Out>>>;

/// Where the reading of the text stands, beside its context. A term that has waited goes on as it stood.
#[derive(Clone, Copy, Default)]
pub struct Now {
    /// how many calls stand around
    pub around: u32,
    /// how many blanks there were when the innermost check began (0 in a text with no check), and how many checks stand outside the term that was taken up
    pub began: Option<u32>,
    outside: u32,
    /// the text is read as a type; as one under a face that splits
    pub in_a_type: bool,
    pub in_a_branch: bool,
    /// of the innermost such type: its place, the blanks before it, and what stood around it
    pub branch: Option<(Place, u32, Around)>,
    /// in a `let`, form or check that stands in a type, whose binders end no text
    pub inside: bool,
    /// in a `let` whose type is inferred
    pub in_a_let: bool,
    /// the next type is written on a binder, and ends when it has met the domain
    pub annotates: bool,
    /// the number of the innermost text at whose end forms and calls stop waiting (seal.rs)
    pub ends: u32,
}

/// How many calls and checks stand around, and whether a check or `let` does.
pub type Around = (u32, usize, bool);

/// How many blanks, levels, moves, jobs, and holes or lifted definitions there were when a check began.
#[derive(Clone, Copy)]
struct Began {
    blanks: u32,
    levels: u32,
    moved: u32,
    jobs: u32,
    made: u32,
}

impl Now {
    /// A check stands around that can wait for the blank.
    pub fn can_wait_for(self, b: u32) -> bool {
        self.began.is_some_and(|it| b < it)
    }
}

struct Later {
    stand_in: BlankId,
    until: Until,
    /// all that is open in what it goes by; none: what it waits for
    sees: Option<Sees>,
    speaks: Speaks,
    /// it has nothing to say of what it waits for now, and can only refuse
    mute: bool,
    /// the type under a face that splits, in a part of which it has waited to the end
    overdue: Option<Place>,
    /// nothing evaluates the term
    unread: bool,
    now: Now,
    go: Go,
}

enum Work {
    Done,
    Unify(Problem),
    Levels(Level, Level),
    /// the blank's type may come to have one element
    Unit(BlankId),
    Term(Box<Later>),
}

struct Job {
    work: Work,
    run: Run,
    site: u32,
    /// its place in the order of posting, which it keeps when it is parked again
    posted: u32,
    /// the next of its run
    next: u32,
    /// a range of `ons`
    on: (u32, u32),
    why: Blocked,
    queued: bool,
    repeated: bool,
    /// the term in whose text it was posted, if that had waited: a place in `resumed`
    resumed: u32,
    /// the stage at which it was last run
    tried: Stage,
    /// the choice of which it comes: a place in `choices`
    chosen: u32,
}

/// A stretch of checking that answers for the comparisons posted in it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Run(u32);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// nothing evaluates what is built in it: the kernel is the first to read it
    Nothing,
    /// what is built is evaluated, so each check has a run of its own, and the smallest term that waits is stood for
    EachPart,
}

struct RunRow {
    reads: Reads,
    waiting: u32,
    jobs: u32,
    /// what stands for the run's term, and the term
    stood: Option<(BlankId, Out)>,
}

/// No run: a level equation or a universe guards no term.
const NO_RUN: Run = Run(0);
const NONE: u32 = u32::MAX;
const ROOM_FOR_WORDS: u64 = 1 << 21;

pub struct Origin {
    pub cx: Cx,
    pub at: Place,
    /// the innermost text that was being read
    pub text: Option<TmId>,
    /// how it is told
    pub what: BlankOrigin,
    /// it was made for a `_`, or for an argument or field that is left out
    pub an_argument: bool,
    pub role: Role,
    /// of a stand-in: the run or the job that lets it through
    by: By,
    narrowed: bool,
}

impl Origin {
    fn new(cx: Cx, at: Place, what: BlankOrigin, role: Role) -> Origin {
        use BlankOrigin::{Field, Implicit, Written};
        let (by, narrowed, text) = (By::Nothing, false, None);
        Origin {
            cx,
            at,
            text,
            what,
            an_argument: matches!(what, Written | Implicit { .. } | Field { .. }),
            role,
            by,
            narrowed,
        }
    }
}

#[derive(Clone, Copy)]
enum By {
    Nothing,
    Run(Run),
    Job(u32),
}

/// On whose account jobs are posted.
struct Account {
    /// until it has a place in `sites`
    site: Option<Site>,
    id: u32,
    /// of the job that is being run
    posted: u32,
    /// the kernel repeats the comparison
    repeated: bool,
}

impl Account {
    fn new(site: Option<Site>, repeated: bool) -> Account {
        let (id, posted) = (NONE, NONE);
        Account {
            site,
            id,
            posted,
            repeated,
        }
    }
}

pub struct Waiting {
    jobs: Vec<Job>,
    ons: Vec<On>,
    /// lists of jobs: job, next
    links: Vec<(u32, u32)>,
    runs: Vec<RunRow>,
    run: Run,
    sites: Vec<Site>,
    /// of each, the innermost text that was being read
    texts: Vec<Option<TmId>>,
    asked: Account,
    woken: VecDeque<u32>,
    woken_terms: VecDeque<u32>,
    /// of each term that was taken up: when it was posted, and the place here of the text in which it stands
    resumed: Vec<(u32, u32)>,
    resuming: u32,
    /// of each in `resumed`, what stands for the term
    stands_for_it: Vec<BlankId>,
    /// how often blanks had moved when a pair was last posted to be run at once, and how many were posted so since they did
    soon: [u32; 2],
    /// where each call of a tactic that has chosen begins (`true`), and each form whose faces wait
    choices: Vec<(Mark, bool)>,
    /// of each call that may be gone past: where its text begins and ends, and whether it has moved something older
    watched: Vec<(Mark, u32, bool)>,
    chosen: u32,
    /// while work comes of a choice: what is frozen without it
    tried: [u32; 2],
    /// comparisons that failed after they had waited, in the run for words: told at the next horizon
    failed: Vec<Finding>,
    /// so many of them are older than the trial in progress
    failed_before: usize,
    /// not 0 where the first failure ends the work; 1 in a trial whose term may be dropped unchecked, so that nothing is left to the kernel
    tries: u32,
    ending: Ending,
    /// what was posted before the trial in progress is not taken up
    floor: u32,
    /// how many walks of the unifier are under way
    walks: u32,
    stage: Stage,
    /// the moves up to which the news has been heard
    heard: u32,
    news: Vec<News>,
    /// the least age of a blank or level that has moved
    oldest: u32,
    /// the age of each that has been solved or pruned
    moved: Vec<u32>,
    /// those in progress
    checks: Vec<Began>,
    /// the first job of the text that is watched
    watched_from: u32,
    /// how many jobs wait, and how many were given up
    live: u32,
    given_up: usize,
    /// the blanks below this have been asked whether their types have one element
    units: u32,
    /// blanks that are asked again, since they were frozen then
    frozen_units: Vec<BlankId>,
    /// by the stage that is next offered to them; in the first place the terms that wait
    due: [Vec<u32>; STAGES.len() + 2],
    origins: Vec<Origin>,
    /// of a blank that was made with its solution, to name a value
    of_a_value: Origin,
    level_origins: Vec<(Place, LevelOrigin, u32)>,
    /// of what the unifier has made for a part of another: the one that was made for a text
    part_of: Map<On, On>,
    /// the job for an equation of levels, by its sides as they were solved then and the posting of which it came
    equations: Map<([Level; 2], u32), u32>,
}

/// Lists that are empty.
#[derive(Default)]
pub struct Room(Vec<RunRow>, Vec<Origin>, Vec<News>);

impl Waiting {
    pub fn trade(&mut self, room: &mut Room) {
        room.0.extend(self.runs.drain(..1));
        std::mem::swap(&mut self.runs, &mut room.0);
        std::mem::swap(&mut self.origins, &mut room.1);
        std::mem::swap(&mut self.news, &mut room.2);
        room.0.clear();
        room.1.clear();
        room.2.clear();
    }
}

impl Waiting {
    /// The job comes of the text that was read from the mark on, until so many jobs had been posted.
    fn is_of(&self, it: &Job, from: Mark, to: u32) -> bool {
        let at = |k: u32| Some((k, *self.resumed.get(k as usize)?));
        let terms = std::iter::successors(at(it.resumed), |it| at(it.1.1));
        let mut posted = terms.clone().map(|it| it.1.0).chain([it.posted]);
        let mut elsewhere = terms.filter(|it| it.0 >= from.resumed);
        posted.any(|k| (from.jobs..to).contains(&k)) && !elsewhere.any(|it| it.1.0 < from.jobs)
    }

    /// A limit has ended all walks and trials.
    pub fn break_off(&mut self) {
        let new = Waiting::default();
        (self.run, self.asked, self.stage) = (new.run, new.asked, new.stage);
        (self.resuming, self.chosen, self.soon) = (NONE, NONE, [0; 2]);
        (self.walks, self.tries, self.floor) = (0, 0, 0);
    }
}

impl Default for Waiting {
    fn default() -> Waiting {
        let run = |reads| RunRow {
            reads,
            waiting: 0,
            jobs: NONE,
            stood: None,
        };
        Waiting {
            jobs: Vec::new(),
            ons: Vec::new(),
            links: Vec::new(),
            runs: vec![run(Reads::EachPart)],
            run: NO_RUN,
            sites: Vec::new(),
            texts: Vec::new(),
            asked: Account::new(None, false),
            woken: Default::default(),
            woken_terms: Default::default(),
            resumed: Vec::new(),
            resuming: NONE,
            stands_for_it: Vec::new(),
            soon: [0; 2],
            choices: Vec::new(),
            watched: Vec::new(),
            chosen: NONE,
            tried: [0; 2],
            failed: Vec::new(),
            failed_before: 0,
            tries: 0,
            ending: Ending::Text,
            floor: 0,
            walks: 0,
            stage: Stage::Walk,
            heard: 0,
            news: Vec::new(),
            oldest: NONE,
            moved: Vec::new(),
            checks: Vec::new(),
            watched_from: 0,
            live: 0,
            given_up: 0,
            units: 0,
            frozen_units: Vec::new(),
            due: Default::default(),
            origins: Vec::new(),
            part_of: Map::default(),
            equations: Map::default(),
            of_a_value: Origin::new(
                Cx::EMPTY,
                Place::default(),
                BlankOrigin::StandIn,
                Role::Unknown,
            ),
            level_origins: Vec::new(),
        }
    }
}

impl El<'_, '_> {
    /// A blank of this type here.
    pub fn blank(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out) {
        // (a let is its value to a blank that the unifier solves)
        let k = match role {
            Role::Free => self.m.outer(cx.k, cx.k.bound),
            _ => cx.k,
        };
        let text = self.told.in_hand;
        (self.w.origins).push(Origin {
            text,
            ..Origin::new(cx, at, what, role)
        });
        let (b, val) = (self.m).new_blank(k, ty, self.w.origins.len() as u32 - 1);
        self.m.row_mut(b).guard = role != Role::Free;
        let tm = self.m.blank_node(b, cx.k);
        (b, Out { tm, val })
    }

    fn stand_in(&mut self, cx: Cx, ty: Val, at: Place) -> (BlankId, Out) {
        self.blank(cx, ty, at, BlankOrigin::StandIn, Role::StandIn)
    }

    /// A blank that the unifier makes of another, in a context of values that extends or restates that one's.
    pub fn blank_like(
        &mut self,
        from: BlankId,
        k: antt_values::Cx,
        ty: Val,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out) {
        let Origin { cx, at, .. } = *self.origin(from);
        let own = self.with_values(cx, self.m.row(from).cx);
        let cx = self.with_values(own, k);
        let it = self.blank(cx, ty, at, what, role);
        self.inherit_age(On::Blank(it.0), On::Blank(from));
        it
    }

    /// A blank that is a type, in a universe of its own.
    pub fn type_blank(
        &mut self,
        cx: Cx,
        at: Place,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out, Level) {
        let next = antt_tree::finding::Blank(self.m.blanks_made()[0]);
        let level = self.level_blank(at, LevelOrigin::UniverseOf(next));
        let (b, out) = self.blank(cx, self.m.universe_at(level), at, what, role);
        (b, out, level)
    }

    pub fn level_blank(&mut self, at: Place, what: LevelOrigin) -> Level {
        self.w.level_origins.push((at, what, NONE));
        self.m.new_level().1
    }

    /// The reading of a value, or a blank that stands for it.
    pub fn quote_or_name(&mut self, cx: Cx, v: Val, ty: Val, at: Place) -> Tm {
        // (in a form what is open is computed when the form is lifted, but for what a hole holds up)
        let mut later = self.infers_by_value(cx) && self.m.open_in(v) != Open::Nothing;
        if later && self.sketch {
            let mut open = Vec::new();
            self.open_in_value(v, &mut open);
            later = !open.into_iter().any(|on| self.hangs_on_a_hole(on));
        }
        if !later && let Some(t) = self.computed_for_a_form(cx, cx.k, v, ty) {
            return t;
        }
        let next = self.m.blanks_made()[0];
        let t = self.m.quote_or_name(cx.k, v, ty, later);
        if let Node::Blank(b) = self.m.node(t)
            && b.0 >= next
        {
            let origin = Origin::new(cx, at, BlankOrigin::StandIn, Role::Unknown);
            self.m.row_mut(b).origin = self.w.origins.len() as u32;
            self.w.origins.push(origin);
        }
        t
    }

    pub fn origin(&self, b: BlankId) -> &Origin {
        let origins = &self.w.origins;
        (origins.get(self.m.row(b).origin as usize)).unwrap_or(&self.w.of_a_value)
    }

    fn origin_mut(&mut self, b: BlankId) -> &mut Origin {
        &mut self.w.origins[self.m.row(b).origin as usize]
    }

    /// Gives the blank another origin.
    pub fn tell_as(&mut self, b: BlankId, at: Place, what: BlankOrigin) {
        let it = self.origin_mut(b);
        (it.at, it.what) = (at, what);
    }

    pub fn tell_level_as(&mut self, p: u32, at: Place, what: LevelOrigin) {
        let it = &mut self.w.level_origins[(p - FIRST_BLANK) as usize];
        (it.0, it.1) = (at, what);
    }

    /// From now on the work comes of this choice, so that what is older than its call is frozen.
    fn come_of(&mut self, chosen: u32) -> (u32, [u32; 2], Frozen) {
        let w = &mut self.w;
        let tried = match w.chosen {
            NONE => self.m.frozen_below(),
            _ => w.tried,
        };
        let call = w.choices.get(chosen as usize);
        let floor = tried.map(|age| age.max(call.map_or(0, |it| it.0.blanks + it.0.levels)));
        let (outer, below) = (replace(&mut w.chosen, chosen), replace(&mut w.tried, tried));
        (outer, below, self.m.freeze_below(floor))
    }

    fn come_back(&mut self, (chosen, tried, frozen): (u32, [u32; 2], Frozen)) {
        (self.w.chosen, self.w.tried) = (chosen, tried);
        self.m.thaw(frozen);
    }

    /// `f` puts in what a tactic has chosen. That, and what still waits in the text between the last two marks, solves nothing older
    /// than the first, now or later.
    pub fn by_a_choice<T>(&mut self, marks: [Mark; 3], f: impl FnOnce(&mut Self) -> T) -> T {
        let ([call, from, to], w) = (marks, &mut self.w);
        w.choices.push((call, true));
        let chosen = w.choices.len() as u32 - 1;
        for k in from.jobs as usize..w.jobs.len() {
            if w.is_of(&w.jobs[k], from, to.jobs) {
                match w.choices.get_mut(w.jobs[k].chosen as usize) {
                    // (the choice of a call inside holds more)
                    Some(inside) if inside.0.jobs > call.jobs => inside.1 = true,
                    _ => w.jobs[k].chosen = chosen,
                }
            }
        }
        let outer = self.come_of(chosen);
        let found = f(self);
        self.come_back(outer);
        found
    }

    /// What `f` compares solves nothing older than the mark, now or later.
    pub fn solving_since<T>(&mut self, mark: Mark, f: impl FnOnce(&mut Self) -> T) -> T {
        self.m.hand_ages_on();
        let w = &mut self.w;
        let of_a_tactic = w.choices.get(w.chosen as usize).is_some_and(|it| it.1);
        w.choices.push((mark, of_a_tactic));
        let outer = self.come_of(self.w.choices.len() as u32 - 1);
        let found = f(self);
        self.come_back(outer);
        found
    }

    pub fn role(&self, b: BlankId) -> Role {
        match self.origin(b).role {
            Role::Free | Role::Instance if self.m.is_frozen(b) => Role::Frozen,
            role => role,
        }
    }

    pub fn is_open(&self, b: BlankId) -> bool {
        self.m.is_wanted(b)
    }

    /// Fills an `Instance`, or a blank whose maker has found its term. What waited for it is queued.
    pub fn fill(&mut self, b: BlankId, by: Out) {
        let here = self.origin(b).cx;
        let tm = self.as_its_leaf_takes_it(here, by.tm);
        let it = At { tm, cx: here.k };
        if self.m.row(b).guard && self.infers_by_value(here) {
            self.lifts.waited.insert(b, it);
        }
        self.m.solve(b, by.val, Some(it));
    }

    /// `a ≡ b` at `ty`, or as types. What waits guards the run in progress. `repeated`: the kernel makes the same comparison on the term
    /// that is built: at its change of mode, at a constructor's indices, at a boundary, or where faces overlap.
    pub fn compare(
        &mut self,
        site: Site,
        ty: Option<Val>,
        a: Val,
        b: Val,
        repeated: bool,
    ) -> Res<Compared> {
        if a == b {
            return Ok(Compared::Held);
        }
        let repeated = repeated && self.is_all_put(site.cx);
        let closed = !a.meta() && !b.meta() || self.nothing_open();
        if repeated && closed && !self.wording && self.may_leave() {
            if cfg!(antt_audit_comparisons) {
                self.audit_what_is_left(site.cx.depth(), [ty.unwrap_or(Val::NONE), a, b]);
            }
            self.m.a_rule();
            return self.settle().map(|()| Compared::Held);
        }
        let pair = unify::Pair::at(site.cx, ty, a, b);
        if self.guessing && !closed {
            self.told.compared.push((pair, site.clone()));
        }
        self.compare_pair(pair, site, repeated)
    }

    /// For the words of a refusal: what was left to the kernel is not computed again beyond a small room.
    /// The first comparison that needs more is noted.
    pub(crate) fn differ_at_small_cost(&mut self, depth: u32, [ty, a, b]: [Val; 3]) -> bool {
        // (a guess is told only if all has held)
        let room = match self.guessing {
            true => u64::MAX,
            false => ROOM_FOR_WORDS.min(self.m.meter.left() / 2),
        };
        let equal = (self.m).within_or_unfinished(room, |m| m.conv(depth as usize, ty, a, b));
        let elsewhere = self.told.dear.is_some_and(|it| it.1 != self.site().at);
        self.told.more_are_dear |= elsewhere && equal.is_err();
        if let (Err(_), ..5, Some(whole)) = (equal, self.told.all_dear.len(), self.unifier.whole) {
            let (&Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let (all, both) = (&mut self.told.all_dear, [whole.a, whole.b]);
            if all.iter().all(|it| (it.1, it.3) != (at, both)) {
                all.push((cx, at, whole.ty.is_none(), both));
            }
        }
        if let (Err(calls), None, Some(whole)) = (equal, self.told.dear, self.unifier.whole) {
            let (Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let long = (*cx, *at, whole.ty.is_none(), [whole.a, whole.b]);
            (self.told.dear, self.told.unfinished) = (Some(long), calls);
            self.told.around_the_dear = self.told.comparing.zip(self.told.again);
        }
        matches!(equal, Ok(false))
    }

    /// For the words of a refusal: the two differ whatever is solved, and a small room shows it.
    pub(crate) fn differ_for_words(&mut self, pair: unify::Pair) -> bool {
        let ask = |el: &mut Self| unify::ask(el, pair);
        let room = (ROOM_FOR_WORDS / 32).min(self.m.meter.left() / 8);
        antt_values::view::within(self, |el| el.m, room, ask) == Some(Asked::No)
    }

    fn compare_pair(&mut self, pair: unify::Pair, site: Site, repeated: bool) -> Res<Compared> {
        self.m.a_rule();
        let (leave, comparing) = (repeated && self.may_leave(), self.told.comparing);
        (self.told.comparing).get_or_insert((
            site.cx,
            site.at,
            pair.ty.is_none(),
            [pair.a, pair.b],
        ));
        let (cx, face) = (site.cx, site.face);
        let outer = replace(&mut self.w.asked, Account::new(Some(site), repeated));
        let found = self.walking(|el| unify::compare(el, pair, leave));
        self.w.asked = outer;
        if cfg!(antt_audit_comparisons)
            && !leave
            && pair.depth == cx.depth()
            && self.nothing_open_in(pair)
        {
            match found {
                Ok(Compared::Held) => self.audit_comparison((cx, face), pair, true),
                Ok(Compared::Differs(_)) => self.audit_comparison((cx, face), pair, false),
                _ => {}
            }
        }
        let settled = match found {
            Ok(Compared::Held | Compared::Waits) => self.settle(),
            _ => Ok(()),
        };
        self.told.comparing = comparing;
        settled.and(found)
    }

    fn walking(&mut self, f: impl FnOnce(&mut Self) -> Res<Compared>) -> Res<Compared> {
        self.w.walks += 1;
        let found = self.in_phase(antt_tree::made::Phase::Unification, f);
        self.note_where_solved();
        self.w.walks -= 1;
        found
    }

    /// `compare`, with the refusal that the rule gives if the two differ. Returns whether the comparison has held.
    pub fn same(
        &mut self,
        site: Site,
        ty: Option<Val>,
        [a, b]: [Val; 2],
        repeated: bool,
        refuse: impl FnOnce(&mut Self, Why) -> Finding,
    ) -> Res<bool> {
        match self.compare(site, ty, a, b, repeated)? {
            Compared::Held => Ok(true),
            Compared::Waits => Ok(false),
            Compared::Differs(why) => Err(refuse(self, why)),
        }
    }

    /// What `f` leaves waiting was asked there.
    pub fn asked_at<T>(&mut self, site: Site, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = replace(&mut self.w.asked, Account::new(Some(site), false));
        let found = f(self);
        self.w.asked = outer;
        found
    }

    /// Where the comparison in progress was asked.
    pub fn site(&self) -> &Site {
        match &self.w.asked.site {
            Some(site) => site,
            None => &self.w.sites[self.w.asked.id as usize],
        }
    }

    /// The context of the comparison that is in hand.
    pub fn compared_in(&self) -> Option<Cx> {
        let posted = || self.w.sites.get(self.w.asked.id as usize);
        self.w.asked.site.as_ref().or_else(posted).map(|it| it.cx)
    }

    /// As they stand: nothing is solved or parked, and nothing is put off for its cost.
    pub fn ask(&mut self, cx: Cx, ty: Option<Val>, a: Val, b: Val) -> Asked {
        let stage = replace(&mut self.w.stage, Stage::Horizon);
        let pair = unify::Pair::at(cx, ty, a, b);
        let found = (self.if_closed(cx, pair)).unwrap_or_else(|| unify::ask(self, pair));
        self.w.stage = stage;
        if cfg!(antt_audit_comparisons) && a != b && self.nothing_open_in(pair) {
            self.audit_comparison((cx, Val::TOP), pair, found == Asked::Yes);
        }
        found
    }

    pub fn stage(&self) -> Stage {
        self.w.stage
    }

    /// How many blanks and levels have been solved.
    pub fn progress(&self) -> u32 {
        self.m.moves()
    }

    /// The unifier's problem waits. A pair guards the run in progress.
    pub fn park(&mut self, problem: Problem, on: &[On], why: Blocked) {
        let run = if problem.guards() { self.w.run } else { NO_RUN };
        let job = self.post(Work::Unify(problem), run, on, why);
        // no stage is left to it, so all that it names wakes it
        if let (Stage::Last, Problem::Pair(p)) = (self.w.stage, problem) {
            let mut all = Vec::new();
            ([p.a, p.b].into_iter().chain(p.ty)).for_each(|v| self.open_in_value(v, &mut all));
            self.wake_by(job, &all);
        }
    }

    /// The problem is run when what has been woken has run.
    pub fn park_soon(&mut self, problem: Problem) {
        // (while nothing moves it may come back without end, and each job is kept)
        let ([then, times], now) = (self.w.soon, self.m.moves());
        self.w.soon = [
            now,
            if then == now {
                times.saturating_add(1)
            } else {
                0
            },
        ];
        if self.w.soon[1] > 64 {
            self.m.meter.tick_steps(size_of::<Job>() as u64);
            self.m.holds_beside(2 * size_of::<Job>());
        }
        let job = self.post(Work::Unify(problem), self.w.run, &[], Blocked::FlexFlex);
        self.w.jobs[job as usize].queued = true;
        self.w.woken.push_back(job);
    }

    /// A comparison that is run again does not post an equation that already waits for it.
    pub(crate) fn park_levels(&mut self, a: Level, b: Level, on: &[On]) {
        let key = ([a, b].map(|l| self.m.solved_level(l)), self.w.asked.posted);
        let (w, again) = (&self.w, key.1 != NONE);
        let waits = |&k: &u32| {
            let it = &w.jobs[k as usize];
            matches!(it.work, Work::Levels(..)) && it.tried <= w.stage
        };
        if !w.equations.get(&key).is_some_and(waits) {
            let job = self.post(Work::Levels(a, b), NO_RUN, on, Blocked::LevelNonUnitary);
            self.w.equations.extend(again.then_some((key, job)));
        }
    }

    fn post(&mut self, work: Work, run: Run, on: &[On], why: Blocked) -> u32 {
