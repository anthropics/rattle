














                            (s.a_try(A_BOUND, |s| s.follows_le(a, b))).unwrap_or(None)
                            false => Branch::Term(it),
                            let it = self.equation(a, b);
                            self.denial(it)
                            true => Branch::Untold,
                        && self.is_flat(self.kid(on, 0)) =>
                        (Some(p), Some(all)) => all.push((step.clone(), p)),
                        [0, 1] => self.order(a, b),
                        [1, 2] => self.order(b, a),
                        _ => *so_far = None,
                        _ => {
                        _ if so_far.is_none() => continue,
                        Branch::Term(n)
                        continue;
                        continue;
                        fields.push(tc.rigid(ty).1);
                        let it = self.read(head, Val::NONE);
                        let ty = tc.m.entry_type(ty, k, j, |_, i| fields[i]);
                        match self.node(it).holes {
                        None => None,
                        None if s.value(a) <= s.value(b) => {
                        self.splits.forced.push(on);
                        self.splits.settled.insert(of);
                        Some(no) => Some(s.absurd(no, s.ty(says))),
                        }
                        }
                        }
                    !matches!(s.head(form), Head::Con(d) if c != d && s.has_no_paths(c))
                    !s.numeral(form).is_some_and(|it| it.is_zero())
                    .extract_if(.., |it| meets(self, &it.1))
                    .map(|it| it.0),
                    // (a value that a match on flat data gives is told whole by a split on that)
                    _ => Branch::Untold,
                    _ if let Some(&n) = terms.iter().find(|&&n| self.node(n).val == head) => {
                    all.push(Branch::Untold);
                    continue;
                    for j in 0..con.fields.len() {
                    if whole == of && left.iter().all(|&k| matches!(all[k], Branch::Con(_))) {
                    let (a, b) = (self.kid(on, 0), self.kid(on, 1));
                    let it = tc.m.apps(it, args.iter().copied());
                    let it = tc.m.replay(frame, value);
                    let mut fields = Vec::new();
                    let p = match s.clash() {
                    let says = s.order(a, b);
                    let value = tc.m.con_value(ConId(data.first_con.0 + k), &fields);
                    match (p, so_far.as_mut()) {
                    match left[..] {
                    None => {
                    None if matches!(self.head(on), Head::Elim(_))
                    None if self.is_recursive(on) && self.recurs(of) => continue,
                    Some(it) => self.equation(on, it),
                    tc.m.force(it)
                    View::Con(c, _) => Branch::Con(c),
                    View::Data(..) if self.tc.m.is_an_empty_type(head) => Branch::Empty,
                    View::Nat(_) | View::Var(_) | View::Proj(..) if head.tag() != Tag::Flex => {
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                && !self.numeral(a).is_some_and(|it| it.is_zero())
                && !to.contains(&(a, b))
                && (self.is_held(whole) || self.is_a_number(whole))
                && a != b
                && self.is_flat(n)
                (1, _) => (usize::from(up), [p, told]),
                (_, true) => (2, [told, p]),
                (Branch::Con(c), Some(form)) => {
                (Branch::Con(c), Some(form)) if c == s.kit.suc => {
                (Branch::Empty, None) => false,
                (Branch::Term(n), Some(form)) => !s.forms_differ(n, form),
                (self.sides_named(says).into_iter()).any(|n| self.is_a_number(n))
                (wanted.iter()).for_each(|&(a, b)| [a, b].into_iter().for_each(|n| s.see(n)));
                // (at another type the case would be computed, and the arguments put, at the wrong type)
                [] => self.stated(self.kit.absurd),
                [k] => match self.a_constant(on, k) {
                _ => (2, [p, told]),
                _ => all.push(n),
                _ => true,
                _ => {
                _ if !met.insert(n) => {}
                all.push(it);
                all.push(match self.view(head) {
                continue;
                continue;
                continue;
                failed
                false => self.class(n).into_iter().find(|&m| outside(self, m)),
                for (&(a, b), so_far) in wanted.iter().zip(&mut proofs) {
                found = true;
                Head::Num(_) => {}
                Head::Suc | Head::Op(_) => todo.extend(self.kids(n)),
                if moves || !plain {
                let head = head.or_broken(&self.broken).unwrap_or(Val::NONE);
                let head = self.tc.a_look(A_LOOK, |tc| {
                let step = s.enter(it, &shape, k, place)?;
                None => Err(Stop::Open(None)),
                None => self.by_each_case(&shape, self.ty(says), each),
                None if s.same(whole, to) => Ok(s.explain(whole, to)),
                Ok(())
                pairs.extend([(a, b), (b, a)]);
                pairs.push((a, b));
                return Ok(());
                return Ok(());
                return Ok((named, Vec::new()));
                return Ok(Default::default());
                s.open_the_case()?;
                s.settle()?;
                s.under(|s, at| s.stated_in((it, goal), &shape, (k, at), &mut wanted))
                self.in_each_case(Split::Term(on), (says, true), &mut |s| s.at_sight(on, says));
                self.know(says, p, From::Case)?;
                self.of_splits.unbounded.insert(it);
                Some(it) => it.1,
                Some(no) => Ok(s.absurd(no, s.ty(says))),
                to.push((a, b));
                true => Some(n),
                unreachable!("data")
                |s: &Self, its: &[N]| its.iter().any(|&n| bounded.iter().any(|&m| s.same(n, m)));
                || !self.may_be_split(on)
                || self.form(on).is_some()
                || self.splits.asked.contains(&whole)
                || self.waits_its_turn(whole)
                }
                }
                }
                }
                }
                });
                });
                },
            !self.splits.bounded.contains(it) && !self.of_splits.unbounded.contains(it)
            );
            .filter(|_| sums.len() >= MANY)
            .iter()
            .map(|&k| self.facts.sums[k]);
            // (a split may need the bound of another, whichever was met first)
            [Branch::Con(c), Branch::Term(n)] | [Branch::Term(n), Branch::Con(c)] => (c, n),
            _ => answer == 1,
            _ => return Err(Stop::Open(None)),
            _ => return Ok(false),
            _ => true,
            failed.extend(bounded.is_empty().then_some((it, named)));
            for (con, k) in data.cons.iter().zip(0..).filter(|it| it.0.sort == sort) {
            found |= !bounded.is_empty();
            found |= form.is_none() && self.ground && self.all_cases_agree(whole, of)?;
            found.push((a, b));
            here && self.known(says).is_none()
            if !(all.contains(&it) || self.of_splits.unbounded.contains(&it) || self.is_compare(n))
            if form.is_none() && !self.is_held(whole)
            if left.len() > 1 + usize::from(compares) {
            if let (Some(a), Some(b)) = (a, b)
            if let Ok(p) = proved {
            if let Says::Le(a, b) = self.says(self.facts.all[k].says) {
            if named.is_empty() {
            if proofs.iter().all(Option::is_none) {
            if self.clash().is_some() || !self.open_a_layer()? {
            if self.clash().is_some() || !self.take_in_what_is_new()? {
            if self.is_a_number(a) {
            if shape.len() > CASES || !self.a_try(A_LOOK, look).unwrap_or(false) {
            let (a, b) = self.equal.joined[k];
            let (frame, moves) = (self.node(of).val, self.is_leaned_on(of, 0));
            let (n, it) = (self.kid(of, 0), Split::Term(self.kid(of, 0)));
            let (named, bounded) = self.bounds_of(it, goal)?;
            let (on, args) = (self.kid(of, 0), self.spine(whole).1);
            let (on, form) = (self.kid(of, 0), self.form(whole));
            let (Some(each), says) = (each, self.order(a, b)) else {
            let (terms, args) = (&args, Vec::from_iter(args.iter().map(|&n| self.shown(n))));
            let (ty, mut all) = (self.type_head(on), Vec::new());
            let (which, proofs) = match (answer, up) {
            let [a, b] = [a, b].map(|n| match outside(self, n) {
            let all = self.branches(whole, of);
            let alone = each.iter().find(|it| !self.proofs.names(it.1, it.0.place));
            let began = self.steps();
            let compares = self.is_compare(on);
            let here = [a, b].into_iter().all(|n| self.is_in_scope(self.shown(n)));
            let left = Vec::from_iter((0..all.len()).filter(|&k| stays(self, all[k])));
            let look = |s: &mut Self| {
            let meets =
            let no = self.absurd(no, self.ty(goal.is));
            let outside = |s: &Self, n| !s.proofs.has(s.needs(n), place);
            let p = match alone {
            let plain = self.has_plain_cases(on);
            let proved =
            let says = match left[..] {
            let says = self.order(a, b);
            let Some((data, sort)) = self.data_of(ty) else {
            let stays = |s: &Self, it| match (it, form) {
            match s.clash() {
            match self.head(n) {
            Rc::<[Branch]>::from(all)
            return Err(Stop::Open(None));
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(self.a_denial(answer / 2, [x, y], &[told], Of::Type(ty)));
            return Ok(self.absurd(no, ty));
            return Ok(true);
            s.a_denial(which, [x, y], &proofs, Of::Type(s.kit.absurd))
            s.follow()?;
            Says::Eq(_, to) if to == form => return Ok(is),
            Says::Le(..) | Says::Implies(..) => {}
            Says::Le(less, _) => a != b && answer == 2 * usize::from(less == a),
            self.follow()?;
            self.follow_the_facts()?;
            self.has_steps()?;
            self.know(says, p, From::Case)?;
            self.of_splits.in_vain += u64::from(bounded.is_empty()) * (self.steps() - began);
            self.splits.asked.insert(whole);
            self.splits.bounded.insert(it);
            self.teaches(goal, no);
            self.toil((failed.len() * bounded.len()) as u64);
            self.toil(all.len() as u64 / 32);
            self.under(|s, place| {
            Split::Sum(says, _) => {
            todo.extend(
            unreachable!("an answer of compare")
            {
            {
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
            }
            }
            }
            }
            });
            })?;
            };
            };
            };
            };
            };
            };
            };
        &mut self,
        (it, goal): (Split, Goal),
        (k, place): (usize, Under),
        // (the answer that was left out has to clash)
        // (with the steps or the terms used up, the value of the case was not read)
        all
        all.retain(|&it| match it {
        all.retain(|it| {
        all.splice(..0, sums.map(|(says, by)| Split::Sum(says, by)));
        all.truncate(all.len() * usize::from(all.len() > MANY));
        for &(whole, of) in self.waiting().iter() {
        for &(whole, of) in self.waiting().iter() {
        for (&(a, b), each) in wanted.iter().zip(proofs) {
        for (a, b) in pairs {
        for k in 0..shape.len() {
        for k in 0..shape.len() {
        for k in facts..self.facts.all.len() {
        for k in joined..self.equal.joined.len() {
        if left_out {
        if let Some(no) = self.clash() {
        if let Some(no) = self.clash() {
        if sums.len() < MANY && awaited.len() <= MANY || self.of_splits.in_vain > IN_VAIN {
        if whole == of || self.form(on).is_some() || !self.has_two_constants(on) {
        kept!(self.of_splits.branches, whole, {
        let (_, at) = own.nth(k).filter(|it| it.0.fields.is_empty())?;
        let (c, to) = match self.branches(whole, of)[..] {
        let (contrary, up) = (self.below(more, less), less == a);
        let (data, sort) = self.data_of(ty)?;
        let (facts, joined) = (self.facts.all.len(), self.equal.joined.len());
        let (form, said) = (self.form(on).ok_or(Stop::Open(None))?, self.says(says));
        let (mut todo, mut all) = (Vec::from_iter(of.flat_map(|(a, b)| [a, b])), Vec::new());
        let (mut todo, mut found) = (Vec::from_iter(all.into_iter().rev()), false);
        let (shape, mut wanted) = (self.shape(it, bottom), Vec::new());
        let [a, b] = [0, 1].map(|k| self.kid(on, k));
        let [x, y] = [a, b].map(|n| self.term(n));
        let answer = self.tc.m.con_ref(c).at as usize;
        let any = !pairs.is_empty();
        let bottom = self.stated(self.kit.absurd);
        let constant = |&it: &N| self.head(it) == Head::Con(c) && self.kids(it).is_empty();
        let Head::Con(c) = self.head(form) else {
        let is = self.explain(on, form);
        let left_out = match said {
        let mut all = Vec::new();
        let mut failed = Vec::<(Split, Vec<N>)>::new();
        let mut found = false;
        let mut found = Vec::new();
        let mut met = Set::default();
        let mut own = data.cons.iter().zip(0..).filter(|it| it.0.sort == sort);
        let mut pairs = Vec::new();
        let mut proofs = vec![Some(Vec::<(Step, P)>::new()); wanted.len()];
        let named = self.unknowns(wanted.iter().copied());
        let no = self.assuming(contrary, &mut |s, p| {
        let on = self.kid(of, 0);
        let proved = self.in_each_case(Split::Term(on), (says, false), &mut |s| {
        let says = self.equation(whole, to);
        let Says::Le(less, more) = said else {
        let sides = if up { [x, y, no] } else { [y, x, no] };
        let Some(to) = self.form(to).filter(constant) else {
        let sums = sums
        let told = [K::CompareLt, K::CompareEq, K::CompareGt][answer];
        let told = self.by(told, &[x, y, is], Of::Untold);
        let ty = self.ty(says);
        let ty = self.type_head(on);
        let value = self.tc.m.con_value(ConId(data.first_con.0 + at), &[]);
        loop {
        loop {
        match said {
        Ok((named, self.unknowns(found.into_iter())))
        Ok(any)
        Ok(found)
        Ok(found)
        Ok(self.by(K::ByContra, &sides, Of::Type(ty)))
        proved.map_or(Ok(false), |p| self.know(says, p, From::Case).map(|()| true))
        self.enter(it, shape, k, place)?;
        self.follow_the_facts()?;
        self.open_the_case()?;
        shape: &Shape,
        Some(self.read(value, ty))
        to: &mut Vec<(N, N)>,
        wanted.retain(|&(a, b)| {
        wanted.truncate(BOUNDS);
        while let Some(it) = (todo.pop()).filter(|_| self.of_splits.in_vain <= IN_VAIN) {
        while let Some(n) = todo.pop().filter(|_| all.len() < 64) {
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
        }
        }
        }
        }
        }
        }
        })
        });
        });
        });
        });
        });
        };
        };
        };
        };
        };
    ) -> Try<bool> {
    /// A match on one of two constants, applied to arguments, is the constant to which both cases come. Whether that was new.
    /// A match whose result is known, or that is a type with an element at hand, tells the form of what it waits for. Whether a fact
    /// Adds to `to` the orders that the case states between terms from outside it, an equation as two. Whether it states any, or is absurd.
    /// Constructor number `k` of the term's type, if it has no field.
    /// Follows the equations and what they make of the facts, without the arithmetic.
    /// In a case of `on`: a proof of the statement from a clash, or from the form of `on`.
    /// The unknowns in the orders that the cases state, and those for which a bound was found.
    /// The unknowns of these numbers.
    /// was added.
    /// Where many splits are open: takes in the orders that one case of a split states and all its cases yield.
    Con(ConId),
    Empty,
    fn a_constant(&mut self, on: N, k: usize) -> Option<N> {
    fn all_cases_agree(&mut self, whole: N, of: N) -> Try<bool> {
    fn at_sight(&mut self, on: N, says: St) -> Try<P> {
    fn bounds_of(&mut self, it: Split, goal: Goal) -> Try<(Vec<N>, Vec<N>)> {
    fn branches(&mut self, whole: N, of: N) -> Rc<[Branch]> {
    fn follow_the_facts(&mut self) -> Try {
    fn open_the_case(&mut self) -> Try {
    fn stated_in(
    fn unknowns(&self, of: impl Iterator<Item = (N, N)>) -> Vec<N> {
    pub fn bound_all_cases(&mut self, goal: Goal, sums: &[usize], awaited: &[N]) -> Try<bool> {
    pub fn invert_matches(&mut self) -> Try<bool> {
    Term(N),
    Untold,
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
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! result, the constant to which both cases come, and bounds that each case yields.
//! What follows from a split in all its cases, and so is known with no branching: the one case that agrees with a match's known
/// A split with more cases is not gone through.
/// Cases are gone through for bounds if so many sums are open, or more terms than that; so many bounds are tried for each split.
/// The steps in which a bound has to follow in a case.
/// The steps in which a case of a match has to show its head, and a case of a split the orders that it states.
/// The steps that the looks which find no bound may take in a search.
/// What a match comes to at one constructor.
const A_BOUND: u64 = 1_000;
const A_LOOK: u64 = 500;
const BOUNDS: usize = 12;
const CASES: usize = 6;
const IN_VAIN: u64 = 8_000;
const MANY: usize = 4;
impl Search<'_, '_, '_> {
pub enum Branch {
use antt_values::{ConId, Set, Tag, Val, View};
use crate::omega::kit::K;
use std::rc::Rc;
use super::cases::{Shape, Step};
use super::facts::From;
use super::proof::{Of, P, Under};
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Stop, Try};
}
}
