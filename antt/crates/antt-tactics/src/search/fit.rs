// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A rule at a goal: the goal tells arguments and levels, each is held to its type, and what is left are premises and unknowns.

use super::proof::{By, Head, Making, Proof};
use super::seeker::{Seeker, bare};
use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of, those_in_brackets};
use crate::matcher::{Binds, Frame, Key, LooksUp, Spine, Var, Vars, in_joins};
use crate::rules::{Copied, Fact};
use crate::tc::{RIGID, Tc};
use antt_values::{Cx, Level, Tm, Val, View};
use std::ops::Range;
use std::rc::Rc;

mod forward;
mod unknowns;
pub(super) use unknowns::{A_WAY, Settled};

/// A function that `hlevel` writes for one goal, its type, and for each argument whether it is a premise.
pub type Shaped = (Tm, Val, Rc<[bool]>);
/// A head that proves a goal at all the arguments of the telescope, and for each whether it is a premise.
pub(super) type Built = (Head, Val, Rc<[bool]>);

#[derive(Clone)]
pub enum Rule {
    /// a variable of function type: level, type, and for each argument whether it is a premise
    Hypothesis(u32, Val, Rc<[bool]>),
    /// a listed lemma, by its number among the facts
    Fact(usize),
    /// of `hlevel`; none, if the goal has no such shape
    Shape(Option<Shaped>),
    /// the constructor of a record type
    Record,
    /// of the constructor at both ends of a path
    Congruence,
    Rewriting,
}

/// A rule with what is known of its arguments.
#[derive(Clone)]
pub struct Instance {
    /// its place among the facts
    fact: Option<usize>,
    /// at the levels `shown`, with a parameter for each other
    head: Head,
    whole: Val,
    shown: Vec<(u32, Level)>,
    /// the levels that are unknowns
    open: Vec<u32>,
    /// of each argument, the level of the rigid variable that stands for it while it is open
    stands: Rc<[u32]>,
    premise: Rc<[bool]>,
    brackets: Rc<[bool]>,
    pub(super) filled: Vec<Option<Proof>>,
    /// what the goal tells and cannot be held to its type while an unknown is open
    waits: Vec<Option<Val>>,
    /// values that count for open arguments, where they have the type
    offered: Rc<[Option<Val>]>,
    /// the type of each argument, over what is filled and what stands for the rest
    pub(super) types: Vec<Val>,
    end: Val,
    /// the goal, until the end has been seen to convert with it
    owed: Option<Val>,
    /// a later type names an open premise, though nothing depends on it
    pub(super) named: bool,
    /// the premises before this place settle no unknown
    from: usize,
    /// those in `⦃ ⦄` before this place have been looked up
    looked_up: usize,
    /// the argument that [`Instance::fill`] fills
    pub(super) next: usize,
    /// the givens that serve with it
    pub(super) uses: Vec<usize>,
}

impl Instance {
    /// The proof of the premise that was handed out last.
    pub fn fill(&mut self, proof: Proof) {
        self.filled[self.next] = Some(proof);
    }

    /// Its end has been seen to convert with the goal.
    pub(super) fn ends_in_the_goal(&self) -> bool {
        self.owed.is_none()
    }

    /// Takes over what a copy has looked up for the premise that it has just handed out.
    pub(super) fn learns(&mut self, copy: &Instance) {
        for k in self.looked_up..copy.looked_up {
            if self.in_brackets(k) {
                self.filled[k] = copy.filled[k];
            }
        }
        self.looked_up = copy.looked_up;
    }

    /// The function that it applies, if no level of that is open.
    pub(super) fn function(&self) -> Option<Tm> {
        match self.head {
            Head::Function(it, _) if self.open.is_empty() => Some(it),
            _ => None,
        }
    }

    fn in_brackets(&self, k: usize) -> bool {
        self.brackets.get(k) == Some(&true)
    }

    fn is_unknown(&self, k: usize) -> bool {
        self.filled[k].is_none() && !self.premise[k]
    }

    pub(super) fn has_unknowns(&self) -> bool {
        !self.open.is_empty() || (0..self.filled.len()).any(|k| self.is_unknown(k))
    }
}

pub trait Records {
    /// Whether proofs of the fields, each found by itself, make a value of this record type.
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool;
}

impl Records for Tc<'_, '_> {
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool {
        super::shapes::goes_by_fields(self, cx, head)
    }
}

/// A rule's telescope at pattern levels, as far as it is applied.
struct Pattern<'r> {
    of: Option<&'r Copied>,
    args: &'r [Arg],
    open: &'r [Var],
    levels: &'r [u32],
}

impl Pattern<'_> {
    fn lacks(&self, b: &Binds, premise: &[bool]) -> bool {
        let settled = self.of.map_or(&[][..], |it| &it.settled_levels);
        let untold = |(arg, premise): (&Arg, &bool)| {
            !premise && arg.open().is_some_and(|it| b.of(it.key).is_none())
        };
        let known = |p: &u32| (b.levels.iter().chain(settled)).any(|it| it.0 == *p);
        self.args.iter().zip(premise).any(untold) || !self.levels.iter().all(known)
    }
}

fn level_of(arg: &Arg) -> u32 {
    match arg.open().map(|it| it.key) {
        Some(Key::Rigid(l)) => l,
        _ => 0,
    }
}

impl Seeker<'_, '_, '_> {
    /// The rule at the goal, if it fits.
    pub fn fits(&mut self, rule: &Rule, goal: Val) -> Option<Instance> {
        let proposed = self.proposed.take();
        match rule {
            Rule::Fact(n) => {
                let facts = self.rules.has.facts.clone();
                let (it, takes) = (&facts[*n], self.beneath(goal).0);
                let applied = it.of.args.len().checked_sub(takes)?;
                let pattern = Pattern {
                    of: Some(&it.of),
                    args: &it.of.args[..applied],
                    open: &it.of.open,
                    levels: &it.of.levels,
                };
                let premise = self.premises_of(it);
                let start = self.unfilled(Some(*n), it.of.whole, pattern.args, premise);
                let proposed = proposed.as_deref().unwrap_or_default();
                let fitted = self.matched(start, &pattern, (it.proves, goal, takes), proposed)?;
                it.fitted.set(true);
                self.rules.search.met.listed_twice |= bare(self.tc, it).is_some();
                Some(fitted)
            }
            Rule::Hypothesis(level, ty, premise) => {
                let (laid, takes) = (self.laid_out(*ty), self.beneath(goal).0);
                let pattern = Pattern {
                    of: None,
                    args: &laid.args[..laid.args.len().checked_sub(takes)?],
                    open: &laid.open,
                    levels: &[],
                };
                let mut start = self.unfilled(None, *ty, pattern.args, premise.clone());
                let listed = &self.rules.has.givens[..self.listed()];
                let given = listed.iter().position(|it| it.variable == Some(*level));
                start.head = Head::Function(self.tc.var(self.cx, *level), given);
                let fitted = self.matched(start, &pattern, (laid.end, goal, takes), &[])?;
                // (for `search` a term serves by standing in the proof)
                let all = (self.rules.has.facts.iter()).filter(|_| !self.rules.search.searches);
                (all.filter(|it| bare(self.tc, it) == Some(*level)))
                    .for_each(|it| it.fitted.set(true));
                Some(fitted)
            }
            Rule::Shape(made) => {
                let (term, ty, premise) = made.clone()?;
                let applied = premise.len().checked_sub(self.beneath(goal).0)?;
                let head = Head::Function(term, None);
                self.built((head, ty, premise[..applied].into()), Some(goal))
            }
            Rule::Record => {
                let head = self.tc.m.force(goal);
                let made = super::shapes::constructor(self.tc, self.cx, head)?;
                self.built(made, None)
            }
            Rule::Congruence => {
                let made = self.congruence(goal)?;
                self.built(made, None)
            }
            Rule::Rewriting => None,
        }
    }

    fn unfilled(
        &self,
        fact: Option<usize>,
        ty: Val,
        args: &[Arg],
        premise: Rc<[bool]>,
    ) -> Instance {
        let of = fact.map(|n| &self.rules.has.facts[n].of);
        Instance {
            fact,
            head: Head::Body(Tm(0)),
            whole: ty,
            shown: Vec::new(),
            open: Vec::new(),
            stands: args.iter().map(level_of).collect(),
            premise,
            brackets: of.map_or(Rc::default(), |it| it.in_brackets.clone()),
            filled: vec![None; args.len()],
            waits: vec![None; args.len()],
            offered: of.map_or(Rc::default(), |it| it.proposed[..].into()),
            types: Vec::new(),
            end: Val::NONE,
            owed: None,
            named: false,
            from: 0,
            looked_up: 0,
            next: 0,
            uses: of.map_or(Vec::new(), |it| it.settled_by.clone()),
        }
    }

    pub(super) fn built(
        &mut self,
        (head, ty, premise): Built,
        owed: Option<Val>,
    ) -> Option<Instance> {
        let first = self.tc.next_rigid();
        premise.iter().for_each(|_| _ = self.tc.rigid(Val::NONE));
        let mut it = self.unfilled(None, ty, &[], premise.clone());
        it.stands = (first..).take(premise.len()).collect();
        (it.head, it.filled) = (head, vec![None; premise.len()]);
        (it.waits, it.owed) = (vec![None; premise.len()], owed);
        self.lay(&mut it, &[], &[])?;
        self.may_keep(it)
    }

    /// Adds what the terms noted from `from` on tell through their types, while something is untold. False at a misfit.
    fn through_types(
        &mut self,
        vars: Vars,
        b: &mut Binds,
        Range {
            start: mut from,
            end,
        }: Range<usize>,
        lacks: impl Fn(&Binds) -> bool,
    ) -> bool {
        let (was, mut fits) = ((b.unread, b.numeral), true);
        b.in_a_type = true;
        while fits && from < b.terms.len().min(end) && lacks(b) {
            let (key, v) = b.terms[from];
            from += 1;
            let wanted = vars.terms.iter().find(|it| it.key == key).map(|it| it.ty);
            if let Some(both) = wanted.zip(self.tc.type_in(self.cx, v)) {
                fits = self.tc.instance(self.cx, vars, both, b);
            }
        }
        (b.in_a_type, b.numeral) = (false, was.1);
        b.unread |= was.0;
        fits
    }

    /// The rule, if `end` matches the goal; at a goal that `takes` arguments, what is left of the rule's type has to.
    fn matched(
        &mut self,
        mut it: Instance,
        pattern: &Pattern,
        (end, goal, takes): (Val, Val, usize),
        proposed: &[Option<Val>],
    ) -> Option<Instance> {
        let (cx, mut both) = (self.cx, (end, goal));
        if takes == 0 {
            // An end that is a variable of the rule's own would fit any goal, and so would one that is applied.
            let its = self.tc.m.force(end);
            let spine = self.tc.spine(its);
            let own = |it: &Spine| matches!(self.tc.m.view(it.head), View::Var(l) if l >= RIGID);
            let applied =
                |it: &Frame| matches!(it, Frame::App(_)) && !self.rules.search.by_normal_forms;
            if spine
                .filter(own)
                .is_some_and(|it| it.frames.iter().all(applied))
            {
                return None;
            }
        } else {
            both.0 = it.whole;
            for &arg in pattern.args {
                let (dom, pi) = self.tc.term_pi(both.0)?;
                let v = match arg {
                    Arg::Settled(v) => v,
                    _ => self.tc.m.var(level_of(&arg) as usize, dom),
