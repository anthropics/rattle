// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `hlevel` (s4 §4.13): `IsProp T`, `IsSet T`, `Discrete T` and `Dec (a ≡ b)` by the structure of the type. At each part every rule is tried, with no bound,
//! so the verdict hangs on no order. It ends by the question where a premise leads.

pub mod leads;
pub mod shape;

use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of};
use crate::no::{Class, Part};
use crate::rules::{Fact, Given as Term, Listed, Lists, Taken, Unopened};
use crate::search::fit::{Instance, Rule};
use crate::search::proof::Proof;
use crate::search::seeker::{Ending, Seeker};
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Cx, Node, Tag, Tm, Val, View};
use leads::{DECIDED, Leads};
use shape::{Cases, Sum, goes_by_cases};
use std::collections::VecDeque;
use std::rc::Rc;

/// The prelude's lemmas that `hlevel` names; from `FIRST_RULE` on they are its own rules.
pub(crate) const LEVELS: [&str; 14] = [
    "retract_prop",
    "retract_set",
    "always",
    "retract_discrete",
    "path_prop",
    "prop_path",
    "Σ_prop",
    "Σ_set",
    "Π_prop",
    "Π_set",
    "⊥_prop",
    "∥∥₁_prop",
    "×_discrete",
    "prop→set",
];
const ALWAYS: usize = 2;
const FIRST_RULE: usize = 4;
const EMPTY: usize = 10;

/// The listed rules and then `hlevel`'s own, and how many are listed.
#[derive(Clone)]
pub struct Rules(Vec<Fact>, usize);

/// The types of which the two speak, if both say one level.
pub fn of_one_level(tc: &mut Tc, cx: Cx, one: Val, other: Val) -> Option<(Val, Val)> {
    let ((b, its), (a, level)) = (tc.level_of(cx, other)?, tc.level_of(cx, one)?);
    (level == its).then_some((a, b))
}

/// Whether the type says a level under its binders.
pub fn says_a_level(tc: &mut Tc, cx: Cx, ty: Val) -> bool {
    tc.level_under(cx, ty, 2).is_some()
}

/// A step at a type that could lead on forever.
#[derive(Clone, Copy, PartialEq)]
enum Step {
    /// `Discrete T` is entered
    Entering,
    /// `Discrete T` is wanted for a goal `Dec (a ≡ b)`
    ByDiscrete,
    Anew,
}

struct Failed {
    goal: Tm,
    /// the types of the variables that were bound there
    bound: Vec<Tm>,
    /// under its two binders too
    inside: bool,
    /// the innermost step around it that barred a goal on the way: the failure holds while that does
    owed_to: Option<usize>,
}

struct Bound {
    ty: Val,
    told: Option<Tm>,
    /// `None`: it may prove something whatever is wanted
    ends_in: Option<Ending>,
    wants: Vec<Ending>,
}

/// A proof, or the statement that is left.
type Came = Res<Result<Val, Tm>>;
/// The goals from which a row of steps across leads here; `None`: no rule is applied that leaves a premise.
type Since<'s> = Option<&'s [Val]>;

#[derive(Default)]
struct Search {
    /// of each fact that carries a statement along a retract: the places of the two types, the two functions and the path
    retracts: Vec<Option<[usize; 5]>>,
    cases: Cases,
    listed: usize,
    /// what a goal that says no level may end in
    wanted: Vec<Ending>,
    /// the goals proved, each with how much was bound there
    proved: Vec<(Tm, usize, Val)>,
    bound: Vec<Bound>,
    failed: Vec<Failed>,
    /// the goals to which steps across have led and that are done with
    row: Vec<(Val, Option<Val>)>,
    /// where those of the innermost row begin
    row_from: usize,
    met_again: bool,
    deciding: Vec<(Val, Step)>,
    /// whether [`Search::by_discrete`] is tried, and whether it was wanted
    by_discrete: (bool, bool),
    barred_by: Vec<usize>,
    /// the rules that have failed at a premise that leads aside
    cut_at: Vec<usize>,
    /// such a premise is looked at again in normal form
    normal_forms: bool,
}

impl Seeker<'_, '_, '_> {
    fn end_of(&mut self, ty: Val) -> Ending {
        self.tc.end_of(ty, self.tc.cx.depth)
    }

    fn decides(&mut self, ty: Val) -> bool {
        let its = self.end_of(ty);
        self.tc
            .dec()
            .is_some_and(|(d, sort)| its == Ending(0, Some([0, d.0, sort])))
    }

    /// What those premises end in that say no level.
    fn wants(&mut self, args: &[Arg], premise: &[bool]) -> Vec<Ending> {
        let premises = args
            .iter()
            .zip(premise)
            .filter(|it| *it.1)
            .filter_map(|it| it.0.open());
        let others = Vec::from_iter(premises.filter(|var| !says_a_level(self.tc, self.cx, var.ty)));
        others.into_iter().map(|var| self.end_of(var.ty)).collect()
    }

    fn wanted_by(&mut self, ty: Val) -> Vec<Ending> {
        let (premise, args) = (
            self.tc.premises(self.cx, ty, &[]),
            self.tc.open_some(ty, &[], usize::MAX).0,
        );
        self.wants(&args, &premise)
    }

    /// With each variable told by its level, so that it reads alike in a longer context.
    fn told(&mut self, ty: Val) -> Tm {
        let (written, depth) = (self.tc.spelled(self.cx, ty, false), self.cx.depth);
        self.tc
            .m
            .substitute(written, &|m, x| m.out().var(depth - 1 - x))
    }

    fn carries_along_a_retract(&mut self, args: &[Arg]) -> Option<[usize; 5]> {
        let place = |tc: &mut Tc, ty: Val| {
            Some(tc.m.force(ty))
                .filter(|it| it.tag() == Tag::Var)
                .and_then(|it| argument_of(args, tc.key_of(it)?))
        };
        // each function of one argument: its place, where it comes from, and where it goes if that is no path
        let (mut maps, tc) = (Vec::new(), &mut *self.tc);
        for (j, var) in args
            .iter()
            .enumerate()
            .filter_map(|(j, arg)| Some((j, arg.open()?)))
        {
            if let (binds, end) = tc.open_some(var.ty, &[], usize::MAX)
                && let [Arg::Open(dom)] = binds[..]
                && let Some(from) = place(tc, dom.ty)
            {
                match tc.ends(end) {
                    Some(_) => maps.push((j, from, None)),
                    None => maps.extend(place(tc, end).map(|to| (j, from, Some(to)))),
                }
            }
        }
        let (back, a, _) = *maps.iter().find(|it| it.2.is_none())?;
        let (to, _, b) = *maps
            .iter()
            .find(|it| it.1 == a && it.2.is_some_and(|b| b != a))?;
        let (from, ..) = *maps.iter().find(|it| Some(it.1) == b && it.2 == Some(a))?;
        Some([a, b?, to, from, back])
    }

    /// The fact fitted at the pairs of what stands for its first type; and the pairs.
    fn along_a_retract(
        &mut self,
        (n, places): (usize, [usize; 5]),
        goal: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Res<Option<(Tm, Instance)>> {
        let (cx, facts, mut noted) = (self.cx, self.rules.has.facts.clone(), self.binds());
        let fits = self.tc.instance(
            cx,
            facts[n].of.vars(self.rules.search.peels),
            (facts[n].proves, goal),
            &mut noted,
        );
        let record = noted.of(facts[n].of.open[places[0]].key).filter(|_| fits);
        // under a call at `Dec`, a premise that is other data may reach the witness
        let in_a_row = cases.in_a_row;
        cases.in_a_row |= record.is_some() && !cases.a_level && !self.decides(goal);
        let made = record.and_then(|ty| self.tc.as_pairs(cx, ty, cases, way));
        cases.in_a_row = in_a_row;
        let Some(Some(made)) = made else {
            return Ok(None);
        };
        let m = &mut *self.tc.m;
        let [pairs, to, from] = [0, 1, 2].map(|k| m.eval_in(cx.env, made[k]));
        let (back, mut proposed) = (
            m.eval_with(cx.env, &[to, from], made[3]),
            vec![None; facts[n].of.args.len()],
        );
        places[1..]
            .iter()
            .zip([pairs, to, from, back])
            .for_each(|(&place, made)| proposed[place] = Some(made));
        self.proposed = Some(proposed);
        let fitted = self.fits(&Rule::Fact(n), goal);
        Ok(fitted.map(|fitted| (made[0], fitted)))
    }

    /// What makes of a proof of `rest` the constant function from `dom`: a call, so that the proof stands under no binder.
    fn always(&mut self, dom: Val, rest: Val) -> Option<Val> {
        let kan = |ty| {
            if let antt_values::Sort::Kan(l) = self.tc.m.sort_of(self.cx.depth, ty) {
                Some(l)
            } else {
                None
            }
        };
        let [k, l] = [dom, rest].map(kan);
        let head = self.tc.of_levels(ALWAYS, &[k?, l?])?;
        let head = self.tc.m.eval_in(self.cx.env, head);
        Some(self.tc.m.apps(head, [dom, rest]))
    }
}

impl Search {
    fn serves(&self, j: usize) -> bool {
        self.bound[j].ends_in.is_none_or(|its| self.is_wanted(its))
    }

    fn is_wanted(&self, its: Ending) -> bool {
        self.wanted.iter().any(|it| it.may_agree(its))
    }

    fn bound_now(&mut self, seeker: &mut Seeker) -> Vec<Tm> {
        self.bound
            .iter_mut()
            .map(|it| *it.told.get_or_insert_with(|| seeker.told(it.ty)))
            .collect()
    }

    /// Whether the goal has failed where each variable that may prove something now was bound too, and each that is named was bound at the same place.
    fn failed_before(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool) -> bool {
        let met = |it: &&Failed| it.goal == goal && (it.inside || !inside);
        if !self.failed.iter().any(|it| met(&it)) {
            return false;
        }
        let (now, depth, terms) = (
            self.bound_now(seeker),
            seeker.tc.cx.depth,
            seeker.tc.m.terms,
        );
        let mut named = vec![false; now.len()];
        for j in (0..=now.len()).rev() {
            if j == now.len() || named[j] || self.serves(j) {
                let told = *now.get(j).unwrap_or(&goal);
                named
                    .iter_mut()
                    .zip(depth..)
                    .for_each(|(named, l)| *named |= terms.mentions(told, l, l + 1));
            }
        }
        let was_bound = |it: &&Failed| {
            (0..now.len()).all(|j| {
                if named[j] {
                    it.bound.get(j) == Some(&now[j])
                } else {
                    !self.serves(j) || it.bound.contains(&now[j])
                }
            })
        };
        let holds = self
            .failed
            .iter()
            .rev()
            .filter(met)
            .find(was_bound)
            .map(|it| it.owed_to);
        self.barred_by.extend(holds.flatten());
        holds.is_some()
    }

    fn fails(&mut self, seeker: &mut Seeker, goal: Tm, inside: bool, from: usize) {
        let owed_to = self.barred_by[from..]
            .iter()
            .copied()
            .filter(|&at| at < self.deciding.len())
            .max();
        let bound = self.bound_now(seeker);
        self.failed.push(Failed {
            goal,
            bound,
            inside,
            owed_to,
        });
    }

    /// Whether the step is under way at this type. To want `Discrete T` where it has been entered is to go round.
    fn bars(&mut self, seeker: &mut Seeker, (ty, step): (Val, Step)) -> bool {
        let same = |it| it == step || (it, step) == (Step::Entering, Step::ByDiscrete);
        let at = self
            .deciding
            .iter()
            .rposition(|it| same(it.1) && seeker.converts(it.0, ty));
        self.barred_by.extend(at);
        at.is_some()
    }

    fn decided(&mut self) {
        self.deciding.pop();
        self.failed
            .retain(|it| it.owed_to.is_none_or(|at| at < self.deciding.len()));
    }

    fn prove(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        seeker.tc.m.deeper();
        if let Some(proof) = seeker.closes(goal) {
            return Ok(Ok(proof.val));
        }
        let from = self.barred_by.len();
        let Some((ty, level)) = seeker.tc.level_of(seeker.cx, goal) else {
            return match self.entered(seeker, goal, since)? {
                Err(left) if since.is_some() => self.by_discrete(seeker, goal, left),
                came => Ok(came),
            };
        };
        match self.as_a_whole(seeker, goal, since)? {
            // something may fit what stands under the two binders; not again for one type
            Err(left) if level == DECIDED && !self.bars(seeker, (ty, Step::Entering)) => {
                let told = seeker.told(goal);
                if self.failed_before(seeker, told, true) {
                    return Ok(Err(left));
                }
                self.deciding.push((ty, Step::Entering));
                let inside = self.entered(seeker, goal, since)?;
                self.decided();
                if inside.is_err() && since == Some(&[]) {
                    self.fails(seeker, told, true, from);
                }
                Ok(inside.or(Err(left)))
            }
            came => Ok(came),
        }
    }

    /// `Dec (a ≡ b)` from `Discrete` of its type.
    fn by_discrete(&mut self, seeker: &mut Seeker, goal: Val, left: Tm) -> Came {
        let cx = seeker.cx;
        let Some((a, b, ty)) = seeker.tc.decides_a_path(cx, goal) else {
            return Ok(Err(left));
        };
        let barred = self.bars(seeker, (ty, Step::ByDiscrete));
        self.by_discrete.1 |= !barred;
        let tc = &mut *seeker.tc;
        let written = tc.m.quote(cx, ty);
        let Some(((dec, sort), level)) = (!barred && self.by_discrete.0)
            .then(|| tc.dec().zip(tc.kan(cx, written)))
            .flatten()
        else {
            return Ok(Err(left));
        };
        let (levels, [x, y], [first, second]) = (
            tc.m.levels(&[level]),
            ["x", "y"].map(|it| tc.m.name(it)),
            [1, 0].map(|x| tc.m.out().var(x)),
        );
        let (dec, [again, family]) = (
            tc.m.reference(Node::Data(dec, sort, levels)),
            [1, 3].map(|by| tc.m.shift(written, by)),
        );
        let between = tc.path_type(family, first, second);
        let decided = tc.app(dec, &[between]);
        let statement = [(y, again), (x, written)]
            .into_iter()
            .fold(decided, |t, (x, dom)| tc.m.out().pi(x, dom, t));
        let statement = tc.m.eval_in(cx.env, statement);
        self.deciding.push((ty, Step::ByDiscrete));
        let came = self.prove(seeker, statement, Some(&[]))?;
        self.decided();
        Ok(came
            .map(|proof| seeker.tc.m.apps(proof, [a, b]))
            .map_err(|other| {
                if left == seeker.written(goal) {
                    other
                } else {
                    left
                }
            }))
    }

    fn entered(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        let (cx, pi) = (seeker.cx, seeker.tc.m.force(goal));
        if pi.tag() != Tag::Pi {
            return self.as_a_whole(seeker, goal, since);
        }
        let Some((dom, _)) = seeker.tc.term_pi(pi) else {
            return Ok(Err(seeker.written(goal)));
        };
        // an argument that the rest does not name, and that can prove nothing, is not bound
        let its = seeker.end_of(dom);
        let idle =
            !self.is_wanted(its) && !says_a_level(seeker.tc, cx, dom) && !seeker.decides(dom);
        if idle {
            let (under, x) = seeker.tc.m.assume(cx, dom);
            let rest = seeker.tc.m.pi_cod(pi, x);
            let written = seeker.rules.kept.written.of(
                seeker.tc,
                under,
                (rest, Val::NONE),
                crate::written::How::Folded,
            );
            if !seeker.tc.m.terms.mentions(written, 0, 1)
                && let rest = seeker.tc.m.eval_with(cx.env, &[Val::DEAD], written)
                && let Some(always) = seeker.always(dom, rest)
            {
                let came = self.prove(seeker, rest, since)?;
                // a later argument may have come to want it
                if came.is_ok() || !self.is_wanted(its) {
                    return Ok(came.map(|it| seeker.tc.m.app(always, it)));
                }
            }
        }
        let wants = seeker.wanted_by(dom);
        self.bound.push(Bound {
            ty: dom,
            told: None,
            ends_in: idle.then_some(its),
            wants,
        });
        while let Some(j) =
            (0..self.bound.len()).find(|&j| !self.bound[j].wants.is_empty() && self.serves(j))
        {
            self.wanted.append(&mut self.bound[j].wants);
        }
        let (in_the_row, mut inside) = (self.row.len(), Tm(0));
        let entered = seeker.enters(pi, |seeker, inner| {
            let met = self.met_again;
            let came = self.while_the_row_grows(seeker, inner, since, Self::prove)?;
            self.met_again |= met;
            Ok(came.map_err(|left| inside = left).ok())
        })?;
        self.bound.pop();
        self.row.truncate(in_the_row);
        self.proved.retain(|it| it.1 <= self.bound.len());
        Ok(entered.ok_or_else(|| {
            let (dom, name) = (
                seeker.written(dom),
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
            );
            seeker.tc.m.out().pi(name, dom, inside)
        }))
    }

    /// The attempt; and again, if it failed at a goal of the row that was under way, while each try proves another.
    fn while_the_row_grows(
        &mut self,
        seeker: &mut Seeker,
        goal: Val,
        since: Since,
        attempt: fn(&mut Self, &mut Seeker, Val, Since) -> Came,
    ) -> Came {
        loop {
            let had = self.row.len();
            self.met_again = false;
            let came = attempt(self, seeker, goal, since)?;
            let new = Vec::from_iter(self.row.drain(had..).filter(|it| it.1.is_some()));
            if came.is_ok() || !self.met_again || new.is_empty() {
                return Ok(came);
            }
            self.row.extend(new);
        }
    }

    fn as_a_whole(&mut self, seeker: &mut Seeker, goal: Val, since: Since) -> Came {
        let in_a_row = since.is_some_and(|it| !it.is_empty());
        if in_a_row {
            let mut met = since
                .unwrap_or_default()
                .iter()
                .map(|&it| (it, None))
                .chain(self.row[self.row_from..].iter().copied());
            if let Some((_, proof)) = met.find(|it| seeker.converts(goal, it.0)) {
                self.met_again |= proof.is_none();
