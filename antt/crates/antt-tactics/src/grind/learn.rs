















                        (_, Says::Eq(a, b)) => self.explain(a, b),
                        (Some(p), _) => p,
                        *asked.entry(all[0]).or_insert_with(|| self.is_said(all[0]))
                        _ => 0,
                        _ => unreachable!("known"),
                        Gives::Form(_, c) => c.0,
                    _ => self.stands_in(&from[j]),
                    break;
                    break;
                    false => Known::Open,
                    Gives::Says(all) if all.len() == 1 => {
                    its => its,
                    Known::No => open = vec![j, j],
                    Known::Open => open.push(j),
                    Known::Yes => continue,
                    Known::Yes => so_far,
                    None => (self.head(a) == Head::Suc).then(|| self.kid(a, 0)),
                    Some(k) => (!k.is_neg()).then(|| self.numeral_term(&k)),
                    to.push(match (self.known(it), self.says(it)) {
                    to.push(self.term(field));
                    true => Known::No,
                    within = place;
                    |it| match it.gives {
                    }
                    });
                    },
                && its.len() + 1 >= self.shape(step.of, goal.is).len()
                && self.way.path.iter().all(|it| it.of != step.of)
                ));
                // A sum that is in sight by now has its equation besides.
                [] => found = Some((it.by, it.end, from)),
                [i, j, ..] => it.open = [i, j],
                [i, j] if i == j => it.open = [i, was[usize::from(was[0] == i)]],
                [j] => shut.push(from[j].clone()),
                _ => false,
                _ => Known::Open,
                _ => match self.is_said(it) {
                break;
                continue;
                for &it in all.iter() {
                for field in self.fields(form).to_vec() {
                if open.len() == 2 {
                Known::No => so_far,
                let form = self.form(*n).expect("a form");
                let known = match &from[j].gives {
                let less = less.map(|less| self.order(b, less));
                let less = match self.numeral(a).map(|k| k - &Int::ONE) {
                let mut contrary = less.into_iter().chain([self.below(b, a)]);
                let step = self.way.path.iter().rfind(|step| step.of == it.of);
                let vars = step.expect("a case").vars.clone();
                match contrary.any(|it| self.known(it).is_some()) {
                match known {
                None => Known::Open,
                None => {
                return Some(step.of);
                Says::Empty | Says::Le(..) => true,
                Says::Eq(..) if self.ground => self.is_plainly_a_proposition(goal.is),
                Says::Eq(a, _) if self.is_a_number(a) => true,
                Says::Eq(a, b) if self.same(a, b) => Known::No,
                Some(_) => Known::No,
                Some(form) if self.head(form) == Head::Con(*c) => Known::Yes,
                Some(step) => from.push(step),
                Split::Order(a, b) | Split::Equal(a, b) => self.is_seen(a) && self.is_seen(b),
                Split::Sum(..) | Split::Family(..) => continue,
                Split::Term(n) => self.is_seen(n) && self.may_be_split(n),
                to.extend(vars.iter().take(it.vars.len()).map(|&x| self.variable(x)));
                to.push(self.explain(*n, form));
                Vec::from_iter(shut.iter().filter(|it| it.of == step.of).map(
                }
                }
                }
                }
                }
                }
                },
                };
                };
            && self.lessons.all.iter().rev().take(1).any(|it| it.by == f)
            _ => (p, Ok(goal.is)),
            _ => Known::Open,
            _ if empty => (p, Err(self.ty(goal.is))),
            _ if self.known(it).is_some() => Known::Yes,
            all.reverse();
            all.sort_by_key(|it| it.from.len());
            all.truncate(KEPT);
            by,
            end,
            for j in first.chain(rest) {
            from: from.into(),
            Gives::Form(n, _) => {
            Gives::Form(n, c) => match self.form(*n) {
            Gives::Itself => Known::Open,
            Gives::Itself => {
            Gives::Says(all) => all.iter().fold(Known::Yes, |so_far, &it| match so_far {
            Gives::Says(all) => {
            goal.is.0 as usize,
            here,
            if found.is_some() {
            if it.end.is_ok_and(|end| end != goal.is) {
            if seen
            its.dedup();
            its.sort_unstable();
            joined,
            known,
            let (from, was, mut open) = (it.from.clone(), it.open, Vec::new());
            let at = self.way.path.binary_search_by_key(&place, |it| it.place);
            let first = was.into_iter().take(from.len().min(2));
            let it = &mut self.lessons.all[k];
            let it = &self.lessons.all[k];
            let mut its =
            let rest = (0..from.len()).filter(|j| !was.contains(j));
            let seen = match step.of {
            let step = at.ok().map(|k| self.way.path[k].clone());
            let step = step.filter(|_| Some(place) > of_the_goal);
            match open[..] {
            match step.filter(|_| from.iter().all(|it| !self.is_stated_over(it, place))) {
            None => Known::Open,
            open,
            Pf::Absurd(no, empty, _) => (no, Err(empty)),
            return p;
            return p;
            return p;
            return self.is_known(&it.gives);
            return Taught::Shut(shut);
            return Taught::Shut(shut.clone());
            Says::Eq(..) => Known::Open,
            Says::Eq(a, b) if self.known_apart(a, b) => Known::No,
            Says::Eq(a, b) if self.same(a, b) => Known::Yes,
            Says::Implies(a, end) if self.is_bottom(end) => match self.says(a) {
            Says::Le(a, b) => {
            self.lam(step.place, &step.vars, it, Of::Untold)
            self.lessons.all.len(),
            self.lessons.said = Some((now, shut.clone()));
            self.toil(shut.len() as u64);
            Some(_) => Known::No,
            Some(step) if step.k == it.k => Known::Yes,
            within,
            {
            || match self.says(goal.is) {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }),
            },
            },
            };
        ];
        all.retain(|it| it.within == Under(0) || alive.binary_search(&it.within).is_ok());
        end.map_or_else(|empty| self.absurd((it, empty), self.ty(goal.is)), |_| it)
        for &place in &needs {
        for k in 0..self.lessons.all.len() {
        for step in shut {
        from.iter().for_each(|it| self.given(it, &mut args));
        from.reverse();
        if !self.proofs.names(p, last) || !(absurd || self.learns(goal)) {
        if all.len() > KEPT * 2 {
        if from.is_empty() || from.len() > CASES || from.len() == around && around > 1 {
        if let Pf::App(f, _) = self.proofs.row(body).is
        if let Some((_, shut)) = self.lessons.said.as_ref().filter(|it| it.0 == now) {
        it.vars.iter().any(|&x| names(x))
        let (all, alive) = (&mut self.lessons.all, &self.way.places);
        let (body, end) = match self.proofs.row(p).is {
        let (joined, known) = (self.equal.joined.len(), self.facts.all.len());
        let (mut from, mut within) = (Vec::<Step>::new(), Under(0));
        let (mut shut, mut found, mut asked) = (Vec::new(), None, Map::default());
        let absurd = matches!(self.proofs.row(p).is, Pf::Absurd(..));
        let around = self.way.path.iter().filter(|it| it.place > within).count();
        let by = (from.iter()).fold(body, |it, step| {
        let empty = self.says(goal.is) == Says::Empty;
        let Gives::Itself = it.gives else {
        let here = self.way.places.last().map_or(0, |it| it.0 as usize);
        let it = self.app(by, &args, of);
        let it = self.app(by, &own, of);
        let last = self.way.path.last().expect("a case").place;
        let mut args = Vec::new();
        let names = |x| self.proofs.has(self.proofs.var(x).needs, place);
        let needs = Vec::from_iter(self.proofs.places(self.proofs.row(body).needs));
        let now = [
        let of = Of::Type(end.map_or_else(|empty| empty, |it| self.ty(it)));
        let of = Of::Type(end.map_or_else(|empty| empty, |it| self.ty(it)));
        let of_the_goal = self.needs_of(self.ty(goal.is));
        let of_the_goal = self.proofs.places(of_the_goal).next();
        let open = [from.len() - 1, 0];
        let own = Vec::from_iter(from.iter().flat_map(|it| it.vars.to_vec()));
        let own = Vec::from_iter(own.into_iter().map(|x| self.variable(x)));
        let Some((by, end, from)) = found else {
        match &it.gives {
        match it {
        match self.says(it) {
        match self.way.path.iter().rfind(|step| step.of == it.of) {
        None
        self.how.means.learns
        self.lessons.all.push(Lesson {
        self.toil((needs.len() + from.len() * from.len()) as u64);
        self.toil(1);
        self.toil(needs.len() as u64);
        self.toil(self.lessons.all.len() as u64);
        Taught::Proof(end.map_or_else(|empty| self.absurd((it, empty), self.ty(goal.is)), |_| it))
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        });
        });
        };
        };
        };
    /// Adds the arguments that a lesson takes for this step.
    /// Among the shut cases, a split of which at most one case is left.
    /// Any proof of the goal serves, however it is found.
    /// cases that would be closed at once
    /// Each lesson is looked at through two steps that were open, so that most cost little.
    /// Notes the lesson of `p`, which closes the case at hand. Gives the proof to use in its place.
    /// the goal that it proves, or the empty type
    /// the innermost place that it names beside these cases
    /// two of `from` that were not known when last looked at
    /// What the case gives is stated over the variables of that place.
    /// what they last said, and how things stood then
    /// Whether the case has the statement, or its contrary, with no search.
    all: Vec<Lesson>,
    by: P,
    end: Result<St, Val>,
    fn given(&mut self, it: &Step, to: &mut Vec<P>) {
    fn is_stated_over(&self, it: &Step, place: Under) -> bool {
    fn stands_in(&mut self, it: &Step) -> Known {
    from: Rc<[Step]>,
    No,
    Open,
    open: [usize; 2],
    Proof(P),
    pub fn all_but_settled(&mut self, shut: &[Step], goal: Goal) -> Option<Split> {
    pub fn is_known(&mut self, it: &Gives) -> Known {
    pub fn is_said(&mut self, it: St) -> Known {
    pub fn learns(&mut self, goal: Goal) -> bool {
    pub fn taught(&mut self, goal: Goal) -> Taught {
    pub fn teaches(&mut self, goal: Goal, p: P) -> P {
    said: Option<([usize; 5], Vec<Step>)>,
    Shut(Vec<Step>),
    within: Under,
    Yes,
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! is known.
//! What a closed case teaches: its proof is a function of what the cases that it names have given, and serves wherever the same
/// Past twice as many lessons, so many are kept: those that name the fewest cases, the latest first.
/// The most cases that one lesson names.
/// What the lessons say of the case at hand.
const CASES: usize = 24;
const KEPT: usize = 192;
impl Search<'_, '_, '_> {
pub enum Known {
pub enum Taught {
pub struct Lessons {
struct Lesson {
use antt_values::{Map, Val};
use crate::int::Int;
use std::rc::Rc;
use super::cases::{Gives, Step};
use super::proof::{Of, P, Pf, Under};
use super::says::{Says, St};
use super::search::Goal;
use super::Search;
use super::splits::Split;
use super::terms::Head;
}
}
}
}
}
