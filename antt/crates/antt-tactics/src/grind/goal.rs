// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The goal taken apart by its form: functions, records, orders, and equations by their parts.

use super::facts::From;
use super::matching::Top;
use super::proof::{Of, P, Pf};
use super::read::quoted;
use super::says::{Says, St};
use super::search::{Goal, Run, Stand};
use super::splits::Split;
use super::terms::{Code, Head, N};
use super::told::{Count, Outside};
use super::trail::kept;
use super::witness::Inside;
use super::{Search, Stop, Try};
use crate::int::Int;
use crate::omega::kit::K;
use antt_values::cube::FIELDS;
use antt_values::{Binder, Map, Name, Node, Set, Tm, Val, View};
use std::rc::Rc;

/// The steps in which a part is sought whole among the facts; and among the fields of shut records, or from lemmas by its name.
const WHOLE: u64 = 30_000;
const BY_NAME: u64 = 200_000;
/// The steps that a search may lose on stuck goals that have computed and are still sought whole.
const STAYS: u64 = 120_000;
/// How many orders and equations of a sum are looked at.
const PARTS: u32 = 64;
/// How many parts of a goal are looked through for a law or a value, and in how many steps.
const INSIDE: u32 = 2_000;
const A_LOOK: u64 = 10_000;
/// After each of so many first binders of a run, what is left is sought among the facts.
const RESTS: usize = 8;

/// How many parts may be proved one inside the other, so that the stack holds them.
const NESTED_PARTS: u64 = 120_000;

impl Search<'_, '_, '_> {
    /// A proof of the statement, with all means.
    pub fn prove(&mut self, it: St) -> Try<P> {
        self.descend();
        self.has_steps()?;
        self.way.inside.0 += 1;
        if self.way.inside.0 > NESTED_PARTS {
            return Err(Stop::Count(Count::Nesting));
        }
        (self.witnesses.by_name.0, self.witnesses.stays.0) = (false, false);
        if matches!(
            self.says(it),
            Says::Each | Says::Record | Says::Implies(..) | Says::ForAll
        ) {
            self.settle()?;
            let since = self.breaks();
            if let Some(no) = self.clash() {
                return Ok(self.absurd(no, self.ty(it)));
            } else if let Some(p) = self.as_a_whole(it)? {
                return Ok(p);
            } else if self.held_inside(it).a_value {
                self.chooses_on(since)?;
            }
        }
        let first = self.first_to_say(it);
        let had = self.of_witnesses.proved.get(&first).copied();
        if let Some(p) = had.filter(|&p| self.serves_here(p)) {
            return Ok(p);
        }
        let p = self.prove_by_form(it)?;
        if matches!(self.says(it), Says::Le(..) | Says::Eq(..)) {
            self.of_witnesses.proved.insert(first, p);
        }
        Ok(p)
    }

    fn prove_by_form(&mut self, it: St) -> Try<P> {
        let whole = Goal { is: it, part: it };
        match self.says(it) {
            Says::Implies(..) | Says::ForAll => self.entered(it),
            Says::Cube => (self.at_hand(it)).ok_or(Stop::Outside(Outside::GoalOverTheInterval)),
            Says::Each => self.by_fields(it),
            Says::Record => self.with_values_for_fields(whole),
            Says::Le(a, b) => self.by_the_contrary(whole, a, b),
            Says::Data if let Some(p) = self.some_datum(it) => Ok(p),
            _ => {
                self.see_statement(it);
                self.close(whole)
            }
        }
    }

    /// For a part that holds a law or a value: a proof from a hypothesis, a field of one, or a lemma that gives it whole.
    fn as_a_whole(&mut self, it: St) -> Try<Option<P>> {
        let (inside, whole) = (self.held_inside(it), Goal { is: it, part: it });
        if !(inside.a_value || inside.a_law || inside.further_in) {
            return Ok(None);
        }
        if let found @ Some(_) = self.at_hand_so(it, true) {
            return Ok(found);
        } else if self.witnesses.unopened.0 {
            return Ok(None);
        } else if self.witnesses.brief.0 {
            return Ok(self.by_its_name(whole));
        }
        if inside.a_value && !self.ground && self.has_shut_hypotheses() {
            let unopened = |s: &mut Self| {
                (s.witnesses.unopened.0, s.witnesses.but_the_goals.0) = (true, true);
                s.prove_by_form(it)
            };
            if let Ok(p) = self.a_try(WHOLE, unopened) {
                return Ok(Some(p));
            }
        }
        if self.has_shut_records()
            && let found @ Some(_) = self.a_field_that_converts(it, BY_NAME)?
        {
            return Ok(found);
        }
        // (the arguments of a named record compute by the equations)
        if self.predicate(it).is_some() {
            let n = self.type_term(it);
            self.see(n);
            if let found @ Some(_) = self.at_hand_so(it, true) {
                return Ok(found);
            }
        }
        let until = self.steps() + WHOLE;
        // (`grind_qf` has no lemma to give it by its name, but an implication may end in it)
        let more = |s: &mut Self| {
            Ok(s.open_a_layer()?
                || s.ground
                    && (s.all_implications()?
                        || s.conclude_so(false)?
                        || s.at_the_goals_variables(true)?))
        };
        while self.steps() < until && self.clash().is_none() && more(self)? {
            // (equations and computing alone: the numbers wait)
            self.follow()?;
            while self.clash().is_none() && self.take_in_what_is_new()? {
                self.follow()?;
            }
            if let found @ Some(_) = self.at_hand_so(it, true) {
                return Ok(found);
            }
        }
        if let found @ Some(_) = self.at_equal_records(it)? {
            return Ok(found);
        }
        Ok(self.by_its_name(whole))
    }

    /// A named predicate from a lemma or an implication that gives it whole.
    fn by_its_name(&mut self, whole: Goal) -> Option<P> {
        let it = whole.is;
        if self.ground || self.predicate(it).is_none() {
            return None;
        }
        let steps = match self.may_come_whole(it, true) {
            true => BY_NAME,
            false if self.may_come_in_a_case(it) => WHOLE,
            false => return None,
        };
        let by_name = |s: &mut Self| {
            s.witnesses.by_name.0 = true;
            s.see_statement(it);
            s.close(whole)
        };
        let wanted = std::mem::take(&mut self.met.wants.wide);
        let found = self.a_try(steps, by_name).ok();
        self.met.a_name_waits |= found.is_none() && self.met.wants.wide;
        self.met.wants.wide |= wanted;
        found
    }

    pub fn held_inside(&mut self, whole: St) -> Inside {
        kept!(self.of_witnesses.inside, whole, {
            let cut = self.tc.met_a_bound;
            let found = crate::tc::within(self, |s| s.tc, A_LOOK, |s| s.look_inside(whole));
            self.tc.met_a_bound = cut;
            found.unwrap_or(Inside {
                a_law: true,
                ..Inside::default()
            })
        })
    }

    fn look_inside(&mut self, whole: St) -> Inside {
        let (mut todo, mut left, mut found) = (vec![(whole, true)], INSIDE, Inside::default());
        let mut met = Vec::new();
        while let Some((it, owed)) = todo
            .pop()
            .filter(|_| left > 0 && !(found.a_law && found.a_value))
        {
            left -= 1;
            self.toil(1);
            met.push(it);
            let head = self.force(self.ty(it));
            match self.view(head) {
                View::Pi(..) | View::Record(..) | View::RecTy(..) => {}
                View::Data(d, ..) if d != self.kit.le.0 => {}
                _ => continue,
            }
            let says = self.says(it);
            let law = self.predicate(it).is_some() || says == Says::ForAll;
            found.further_in |= law || says == Says::Record;
            found.a_law |= owed && law;
            match says {
                _ if !owed && found.further_in => {}
                Says::Implies(premise, end) => todo.extend([(premise, false), (end, owed)]),
                Says::Sum => todo.extend(self.inner(it).into_iter().map(|it| (it, false))),
                Says::ForAll => {
                    let pi = self.former(it);
                    let dom = self.tc.m.pi_dom(pi);
                    let end = self.end_at_a_variable(pi, dom);
                    todo.push((self.stated(end), owed));
                }
                Says::Each => todo.extend(self.parts(it).iter().map(|&it| (it, owed))),
                Says::Record => found.a_value |= owed,
                _ => {}
            }
        }
        // (what holds nothing need not be gone through again for each of its parts)
        if !(found.a_law || found.a_value || found.further_in) {
            met.truncate(if left > 0 { met.len() } else { met.len() / 2 });
            (self.of_witnesses.inside).extend(met.into_iter().map(|it| (it, found)));
        }
        found
    }

    /// Enters a run of binders at one place, and takes the arguments as facts. What is left after a binder may be at hand.
    fn entered(&mut self, it: St) -> Try<P> {
        let whole = self.ty(it);
        self.under(|s, place| {
            let (mut vars, mut end, mut rests) = (Vec::new(), it, Map::default());
            while matches!(s.says(end), Says::Implies(..) | Says::ForAll) {
                s.way.depth.0 += 1;
                let pi = s.former(end);
                (rests.entry(s.tc.m.text_in(pi))).or_insert((vars.len(), end));
                let (dom, name) = (s.tc.m.pi_dom(pi), s.tc.m.terms.binder(s.tc.m.text_in(pi)));
                let (x, value) = s.assume(place, name, dom, From::Goal)?;
                vars.push(x);
                s.way.bound.push(x);
                end = match s.says(end) {
                    Says::Implies(_, end) => end,
                    _ => {
                        let cod = s.tc.m.pi_cod(pi, value);
                        s.stated(cod)
                    }
                };
                if vars.len() <= RESTS && s.says(end) == Says::ForAll {
                    s.settle()?;
                    if let Some(rest) = s.at_hand(end) {
                        return Ok(s.lam(place, &vars, rest, Of::Type(whole)));
                    }
                }
            }
            let (all, had) = (vars.clone(), s.facts.functions.len());
            let run = Run {
                rests,
                vars: all,
                end,
                had,
            };
            s.way.run.set(Some(Rc::new(run)));
            let body = s.prove(end)?;
            Ok(s.lam(place, &vars, body, Of::Type(whole)))
        })
    }

    /// The end of a run of binders, from a function that has come since and states what was left before one of them.
    fn by_the_run(&mut self, goal: Goal) -> Option<P> {
        let run = self.way.run.get().clone().filter(|it| it.end == goal.is)?;
        let new = self.facts.functions.get(run.had..)?.to_vec();
        self.toil(new.len() as u64);
        for law in new {
            let pi = self.former(law.says);
            let Some(&(k, rest)) = run.rests.get(&self.tc.m.text_in(pi)) else {
                continue;
            };
            let (from, to) = (self.type_term(law.says), self.type_term(rest));
            [from, to].into_iter().for_each(|n| self.add(n));
            self.follow().ok()?;
            if self.head(from) == self.head(to) {
                // (a part that waits on a term whose value is known computes once it is in sight)
                let parts = self.kids(from).iter().zip(self.kids(to));
                let apart =
                    Vec::from_iter(parts.filter(|it| !self.same(*it.0, *it.1)).map(|it| *it.1));
                apart.into_iter().for_each(|n| self.see(n));
                self.follow().ok()?;
            }
            if self.same(from, to) {
                let path = self.explain(from, to);
                let f = self.moved(path, law.by, self.ty(rest));
                let args = Vec::from_iter(run.vars[k..].iter().map(|&x| self.variable(x)));
                return Some(self.app(f, &args, Of::Type(self.ty(goal.is))));
            }
        }
        None
    }

    /// Proves each field from the same facts.
    fn by_fields(&mut self, it: St) -> Try<P> {
        // (a field may name only some of a predicate's arguments, and need a lemma that another one shows)
        if !self.ground && self.predicate(it).is_some() {
            let name = self.type_term(it);
            (self.kids(name).to_vec().into_iter()).for_each(|n| self.see(n));
        }
        let parts = self.parts(it);
        let (ty, head) = (self.ty(it), self.former(it));
        let labels = self.tc.m.labels(head);
        let whole = |s: &mut Self, all: Vec<P>| s.pf(Pf::Rec(labels, all.into()), Of::Type(ty));
        self.part_by_part(
            it,
            parts.len(),
            Vec::new(),
            (&|s, k| s.prove(parts[k]), &whole),
        )
    }

    /// `a ≤ b`, by refuting `b < a`.
    fn by_the_contrary(&mut self, goal: Goal, a: N, b: N) -> Try<P> {
        if let Some(p) = self.at_hand(goal.is) {
            return Ok(p);
        }
        // (0 counts as met from here on, among the numbers that are tried as values)
        self.numeral_term(&Int::ZERO);
        self.under(|s, place| {
            let contrary = s.below(b, a);
            let (x, _) = s.assume(place, Name(0), s.ty(contrary), From::Goal)?;
            let is = s.stated(s.kit.absurd);
            let body = s.close(Goal { is, ..goal })?;
            Ok(s.by_contra([a, b], (place, x), body))
        })
    }

    /// `grind_qf` takes an element at hand before a constant, and a field of one after it.
    pub fn some_datum(&mut self, it: St) -> Option<P> {
        let head = self.former(it);
        let plain =
            self.ground && self.tc.m.kind_of(head).is_some() && self.tc.m.parts(head).len() == 2;
        let first = (0..self.facts.all.len())
            .filter(|_| plain)
            .find(|&k| self.former(self.facts.all[k].says) == head);
        let first = first.map(|k| self.facts.all[k].by);
        let had = if self.ground {
            first.or_else(|| self.at_hand(it))
        } else {
            None
        };
        let whole = had.filter(|&p| !matches!(self.proofs.row(p).is, Pf::Proj(..)));
        whole.or_else(|| self.a_bare_constructor(it)).or(had)
    }

    /// The first constructor with no field, of data with no index and no path.
    pub fn a_bare_constructor(&mut self, it: St) -> Option<P> {
        let (ty, head) = (self.ty(it), self.former(it));
        let value = *self.constants_of(head).first()?;
        Some(self.val(value, ty))
    }

    /// Whether what is left of the goal holds by now.
    pub fn test(&mut self, goal: Goal) -> Try<Stand> {
        let it = goal.is;
        match self.says(it) {
            Says::Empty => return Ok(Stand::Open),
            Says::Eq(a, b) if self.same(a, b) => return Ok(Stand::Proved(self.explain(a, b))),
            Says::Eq(a, b) if self.is_a_number(a) => {
                let may = self.value(a) == self.value(b);
                let found = if may { self.follows_eq(a, b)? } else { None };
                return Ok(found.map_or(Stand::Open, Stand::Proved));
            }
            Says::Eq(a, b) if let Some(p) = self.an_equation_at_hand(it, a, b) => {
                return Ok(Stand::Proved(p));
            }
            Says::Opaque if let Some(stand) = self.as_it_stands(it)? => return Ok(stand),
            Says::Opaque if let Some(p) = self.by_the_run(goal) => return Ok(Stand::Proved(p)),
            Says::Opaque if let Some(p) = self.still_whole(goal) => return Ok(Stand::Proved(p)),
            Says::Opaque if (self.ground || self.witnesses.stays.0) && self.a_law_may_give(it) => {
                return Ok(match self.outright_or_tried(it, false, 0)? {
                    Ok(p) => Stand::Proved(p),
                    Err(split) => split.map_or(Stand::Open, Stand::Asks),
                });
            }
            Says::Opaque if let Some(p) = self.as_computed(it)? => return Ok(Stand::Proved(p)),
            Says::Opaque if self.holds_inside(it).is_none() => {}
            Says::Sum | Says::Eq(..) => {}
