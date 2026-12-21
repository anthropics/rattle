// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unifier is conversion with this handler at blanks (s5 §5.3, §5.9).

mod cases;
mod guess;
mod record;
mod scan;
mod solve;

use crate::wait::{On, Role, Stage};
use crate::{Cx, El, Res};
use antt_tree::Finding;
use antt_tree::finding::{Blocked, LevelOrigin, Why};
use antt_values::conv::{self, Answer, Conv, Host, Judgment, Said};
use antt_values::hash::{Map, Set};
use antt_values::view::Sort;
use antt_values::{BlankId, Entry, Kind, Level, Machine, Name, Node, Open, Tag, Tm, Val, View};
pub use guess::{Guess, arguments_of_calls, as_it_stood, guessed};
pub use record::{contract, contract_to_tell, give_laws, give_unit, give_units, refine_to_product};
use solve::Tried;
pub use solve::prune;

/// `a ≡ b` at `ty`, or as types. Faces and symbols are already put into all three.
#[derive(Clone, Copy)]
pub struct Pair {
    /// the first level that is free
    pub depth: u32,
    pub ty: Option<Val>,
    pub a: Val,
    pub b: Val,
    /// the unifier's own; 0 at first
    pub more: u32,
}

impl Pair {
    pub fn at(cx: Cx, ty: Option<Val>, a: Val, b: Val) -> Pair {
        Pair {
            depth: cx.depth(),
            ty,
            a,
            b,
            more: 0,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Problem {
    Pair(Pair),
    /// the universe of this blank's solution is owed
    Sort(BlankId),
}

impl Problem {
    pub fn guards(&self) -> bool {
        matches!(self, Problem::Pair(_))
    }
}

pub enum Compared {
    Held,
    /// it, or a part of it, has been parked
    Waits,
    Differs(Why),
}

/// What a question that solves nothing comes to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Asked {
    Yes,
    No,
    Waits(crate::wait::On),
}

#[derive(Default)]
pub struct State {
    /// the blanks that were split
    split: Vec<BlankId>,
    /// of a field's blank: its record's blank, and its label
    field_of: Map<BlankId, (BlankId, Name)>,
    /// how many jobs there were when a call or a check last had its last word
    pub spoke: u32,
    /// whether `the_way_back` and `what_stood_beside` have solved a blank
    gave: [bool; 2],
    /// calls of one definition that have met while an argument may have been an open blank
    pub calls: Vec<(Pair, crate::wait::Site)>,
    pub met: Set<[Val; 2]>,
    /// why the comparison in hand differs
    why: Why,
    /// another comparison, which was run meanwhile, has failed
    failed: Option<Finding>,
    /// the comparison in hand as its rule made it, and those of which parts wait
    pub whole: Option<Pair>,
    wholes: Vec<Pair>,
    /// the number of the binders that the one in hand opens, and those of the others
    opens: (u32, Vec<u32>),
    /// pairs that the rule for cases did not decide, with the blanks that stopped it
    in_vain: Map<(Val, Val, [u32; 2]), Vec<conv::On>>,
    /// the types of the comparison in hand were last looked at for this blank
    looked: Option<BlankId>,
    /// by the number of a comparison, what its dear questions at a horizon have taken
    paid_in_vain: Map<u32, u64>,
    /// cases whose head forms the rule for cases did not reach within its allowance
    dear: Set<Tm>,
    /// in the audit build: where a pair that was left to the kernel differs, or else could not be compared
    pub left_apart: Vec<(Option<antt_tree::Place>, bool)>,
    /// the stuck sides against which it has met its bound in the run that decides
    pub at_the_bound: Set<Tm>,
    /// what the kernel has said of long comparisons; only a run that decides asks
    pub judged: Map<Vec<u8>, antt_tree::made::Answer>,
}

type C<'c, 'a, 'h> = Conv<'c, 'h, El<'a, 'h>>;

/// The work that a head form may take before a horizon.
const A_LOOK: u64 = 1 << 14;

/// In the order of the words that a pair carries; the first two are conversion's.
const REASONS: [Blocked; 15] = {
    use Blocked::*;
    [
        TypeNotKnown,
        LevelNonUnitary,
        Hole,
        NotAPattern,
        NonLinear,
        UnfoldedSince,
        Occurs,
        Scope,
        ScopeUnread,
        OccursUnread,
        PruningTypeIllFormed,
        FlexFlex,
        TermWaits,
        StuckElimination,
        NotInvertible,
    ]
};
const UNDER_FACE: u8 = REASONS.len() as u8;

fn word(why: Blocked) -> u8 {
    REASONS.iter().position(|&it| it == why).expect("a reason") as u8
}

impl<'h> Host<'h> for El<'_, 'h> {
    #[inline(always)]
    fn machine(&self) -> &Machine<'h> {
        self.m
    }

    #[inline(always)]
    fn machine_mut(&mut self) -> &mut Machine<'h> {
        self.m
    }

    fn would_be_chosen(&self, b: BlankId) -> bool {
        self.is_of_an_entry(b)
    }

    fn is_last(&self) -> bool {
        self.stage() == Stage::Last
    }

    fn calls_have_met(&mut self, depth: u32, [a, b]: [Val; 2]) {
        if self.tree.decls() > 0 && !self.is_in_a_try() && self.unifier.met.insert([a, b]) {
            whole(self);
            let (of, site) = (
                self.unifier.whole.expect("a comparison"),
                self.site().clone(),
            );
            (self.unifier.calls).push((Pair { depth, a, b, ..of }, site));
        }
    }

    fn blank(c: &mut Conv<'_, 'h, Self>, j: Judgment) -> Said {
        at_blank(c, j)
    }

    fn types_first(c: &mut Conv<'_, 'h, Self>, whole: Judgment) {
        let (mut found, why) = (Vec::new(), c.host.unifier.why.take());
        c.within_its_own(A_LOOK, |m| m.stuck_parts(whole, &mut found));
        let until = c.meter.spent() + A_LOOK;
        for j in found {
            let (now, on) = ([j.a, j.b], [j.a, j.b].map(|v| c.blocker(v)));
            let left = until.saturating_sub(c.meter.spent());
            let wanted = c.host.unifier.looked.filter(|&b| c.is_wanted(b));
            let open = |k: &usize| wanted.is_some() && [on[*k], on[1 - k]] == [wanted, None];
            // (the part that tells it may tell more)
            if let Some(k) = (0..2).find(open).filter(|_| left > 0 && !c.is_cut())
                && let Some(Said::Again(a, b)) =
                    cases::invert(c, j, now[k], [now[1 - k], j.met[1 - k]], left)
            {
                c.premise(j.cx, Val::NONE, a, b);
            }
        }
        c.host.unifier.why = why;
    }

    fn levels(&mut self, l: Level, m: Level) -> Answer {
        match self.levels_equal(l, m) {
            Compared::Held => Answer::Holds,
            Compared::Waits => Answer::Waits,
            Compared::Differs(why) => {
                self.unifier.why = why;
                Answer::Differs
            }
        }
    }

    fn park(&mut self, it: conv::Pair, on: &[conv::On]) {
        let mut seen = antt_values::Set::default();
        let new = |it: &On| on.len() < 2 || seen.insert(*it);
        let all = Vec::from_iter(on.iter().map(|&it| waits_on(it)).filter(new));
        let why = match REASONS.get(it.why as usize) {
            Some(&why) => why,
            None => Blocked::UnderFace(self.show(self.site().cx, Val::TOP)),
        };
        let pair = Pair {
            depth: it.depth,
            ty: it.ty.some(),
            a: it.a,
            b: it.b,
            more: whole(self),
        };
        // (one that was given up wakes nothing)
        let unsolved = |it| match it {
            conv::On::Blank(b) => self.m.solution(b).is_none(),
            it => self.m.is_open(it),
        };
        match on.iter().all(|&it| unsolved(it)) {
            true => El::park(self, Problem::Pair(pair), &all, why),
            false => self.park_soon(Problem::Pair(pair)),
        }
    }

    fn catch_up(&mut self) -> bool {
        self.unifier.failed = self.run_woken().err();
        self.unifier.failed.is_none()
    }

    fn may_judge(&mut self) -> bool {
        let it = self.unifier.whole.map(|it| from_its_start(self, it));
        let depth = self.site().cx.depth();
        self.tree.decls() > 0 && it.is_some_and(|it| it.depth == depth && self.nothing_open_in(it))
    }

    fn judges(&mut self, share: &mut Option<u64>) -> Option<bool> {
        let (it, site) = (from_its_start(self, self.unifier.whole?), self.site());
        let found = self.judged((site.cx, site.face, Some(site.at)), it, share);
        found.unwrap_or_else(|no| {
            self.unifier.failed = Some(no);
            Some(false)
        })
    }

    fn keeps(c: &mut Conv<'_, 'h, Self>, j: Judgment) -> bool {
        if cfg!(antt_audit_comparisons) && !c.host.wording {
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            c.host.audit_what_is_left(j.cx.depth, [ty, j.a, j.b]);
        }
        c.host.wording && {
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            c.host.differ_at_small_cost(j.cx.depth, [ty, j.a, j.b])
        }
    }
}

/// The number of the comparison in hand, from 1.
fn whole(el: &mut El) -> u32 {
    let whole = el.unifier.whole.as_mut().expect("a comparison");
    if whole.more == 0 {
        el.unifier.wholes.push(*whole);
        el.unifier.opens.1.push(el.unifier.opens.0);
        whole.more = el.unifier.wholes.len() as u32;
    }
    whole.more
}

/// The comparison as its rule asked it.
pub fn from_its_start(el: &El, it: Pair) -> Pair {
    if it.more == 0 {
        it
    } else {
        as_it_was_asked(el, it)
    }
}

/// The comparison of which this one is a part.
pub fn as_it_was_asked(el: &El, part: Pair) -> Pair {
    el.unifier.wholes[part.more as usize - 1]
}

fn waits_on(on: conv::On) -> On {
    match on {
        conv::On::Blank(b) => On::Blank(b),
        conv::On::Level(p) => On::Level(p),
    }
}

fn sides(pair: Pair) -> [Val; 3] {
    [pair.ty.unwrap_or(Val::NONE), pair.a, pair.b]
}

/// Solves what is forced and parks what must wait. `leave`: parts with nothing open may be left to the kernel.
/// An `Err` is the failure of another comparison, which was run meanwhile.
pub fn compare(el: &mut El, pair: Pair, leave: bool) -> Res<Compared> {
    let (outer, stage) = (el.unifier.why.take(), el.stage() as u32);
    let whole = el.unifier.whole.replace(pair);
    let opens = match pair.more.checked_sub(1) {
        Some(k) => el.unifier.opens.1[k as usize],
        None => el.m.a_comparison(sides(pair)),
    };
    let around = std::mem::replace(&mut el.unifier.opens.0, opens);
    let looked = std::mem::take(&mut el.unifier.looked);
    // (for words the universes of two types with other heads are asked last, so that types that differ decide no level)
    let last = el.wording && pair.ty.is_none() && {
        let [one, other] = [pair.a, pair.b].map(|v| (v.tag(), el.m.head_call(v).0));
        one != other || one.0 != Tag::Pi && one.1.is_none()
    };
    let mut answer = match pair.ty.is_some() || last || levels_first(el, pair) {
        true => Conv::new(el).unify((pair.depth, opens), sides(pair), stage, leave),
        false => Answer::Differs,
    };
    if last && answer != Answer::Differs && !levels_first(el, pair) {
        answer = Answer::Differs;
    }
    (el.unifier.opens.0, el.unifier.looked) = (around, looked);
    let why = std::mem::replace(&mut el.unifier.why, outer);
    el.unifier.whole = whole;
    if let Some(failed) = el.unifier.failed.take() {
        return Err(failed);
    }
    Ok(match answer {
        Answer::Holds => Compared::Held,
        Answer::Waits => Compared::Waits,
        Answer::Differs => Compared::Differs(why),
    })
}

/// A parked problem, at `el.stage()`.
pub fn resume(el: &mut El, problem: Problem) -> Res<Compared> {
    match problem {
        Problem::Pair(pair) => compare(el, pair, el.may_leave_again()),
        Problem::Sort(b) => Ok(solve::owed_universe(el, b)),
    }
}

/// As they stand: nothing is solved or parked.
pub fn ask(el: &mut El, pair: Pair) -> Asked {
    match Conv::new(el.m).ask(pair.depth, sides(pair)) {
        Ok(()) => Asked::Yes,
        Err(None) => Asked::No,
        Err(Some(on)) => Asked::Waits(waits_on(on)),
    }
}

/// On a face, the value of the term behind a bare stand-in, if its comparisons hold there.
pub fn through_face(el: &mut El, v: Val) -> Option<Val> {
    let View::Blank(g, at) = el.m.view(v) else {
        return None;
    };
    let (tm, cx, own) = (el.behind(g)?, el.origin(g).cx.k, el.m.row(g).cx);
