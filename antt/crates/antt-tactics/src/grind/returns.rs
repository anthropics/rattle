// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the arithmetic hands back to the equations: answers of `compare`, settled cases of operations, equal arguments, numbers
//! with one value, and successors.

use super::numbers::Solved;
use super::plain::no_value;
use super::proof::Of;
use super::says::Says;
use super::search::Goal;
use super::splits::Split;
use super::sums::Lin;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::trail::{Now, Number, Once, Stack, Table, undone};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::K;
use antt_values::{Map, Set, Tag};
use std::rc::Rc;

/// How many layers of constructors are gone through in arguments that may be equal.
const LAYERS: u32 = 4;
const ANY: u32 = u32::MAX;

/// `grind` reads `t + c` as a successor up to this `c`; `grind_qf` does if it has so many steps left for each unit of `c`.
const PEELED: u64 = 8;
const A_STEP: u64 = 400;

/// How many pairs of numbers the values are made to keep apart, and how many parts of a goal count as near it.
const KEPT: usize = 16;
const NEAR: usize = 64;
/// One part in so many of a search's steps may go into keeping more pairs apart.
const FOR_MANY: u64 = 64;
/// A number on which a match waits is split if it is known to be no more than this: in `grind`, and in `grind_qf`.
const FEW: [i128; 2] = [8, 256];
/// The steps in which to see that a type asks for no value at a successor.
const A_LOOK: u64 = 5_000;

undone! {
    pub struct Returns {
        /// terms whose classes have grown, for numbers.rs
        pub joined: Stack<N>,
        pub gone_through: Number,
        seen: Number,
        /// the numbers that stand in calls and values, and the first for each sum
        arguments: Once<N>,
        sums: Table<Rc<Lin>, N>,
        /// when the calls were last gone through in vain: the version of the values, and how many arguments, terms in sight and
        /// joins there were; and the calls that may hold two numbers of one value
        scanned: Now<([u64; 4], Rc<[N]>)>,
        compares: Stack<N>,
        /// the matches on numbers
        matches: Stack<N>,
        answered: Once<N>,
        /// how many operations had their case looked for, and at what depth of cases; those whose case is settled
        looked: Number,
        looked_at: Number,
        pub settled: Once<N>,
        /// those between whose arguments an order has become known, and how many of them have been looked at
        pub ordered: Stack<N>,
        ordered_looked: Number,
        /// orders that the values were made to keep though no fact asks for them
        kept_apart: Now<Vec<(bool, N, N)>>,
        /// numbers that were held against their values, with the depth; each `min` or `max` whose arguments were compared, with `!depth`
        forced: Once<(N, u64)>,
        /// the numbers on which an operation or a match waits, and how far the terms in sight have been gone through for them
        to_force: Once<N>,
        seen_to_force: Number,
        /// sums that were read as successors, and numbers that were asked whether they are above 0
        peeled: Once<N>,
        above: Once<(N, u64)>,
        /// how often the goal has gone on at a successor
        gone_on: Number,
    }
}

/// What a term is at the values.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Is {
    Number(Lin),
    Class(N),
    Made(Head, Vec<u32>),
}

#[derive(Default)]
struct Looks {
    solved: Option<Solved>,
    of: Map<(N, u32), u32>,
    known: Map<Is, u32>,
}

impl Search<'_, '_, '_> {
    /// A `compare a b` whose answer is known gives its order, equal sums are joined, and an operation whose case is settled gives its
    /// equation. Whether anything was added.
    pub fn hand_back(&mut self) -> Try<bool> {
        let mut more = false;
        while let Some(&n) = self.equal.seen.get(self.numbers.back.seen.at()) {
            self.numbers.back.seen.0 += 1;
            if matches!(self.head(n), Head::Op(_)) && self.is_compare(n) {
                self.numbers.back.compares.push(n);
            }
            if matches!(self.head(n), Head::Elim(_)) && self.is_a_number(self.kid(n, 0)) {
                self.numbers.back.matches.push(n);
            }
            if self.summands(n).is_none() {
                more |= self.one_sum(n);
            } else if let sum = self.lin(n)
                && sum.terms.is_empty()
                && self.form(n).is_none()
            {
                let k = self.numeral_term(&sum.c);
                self.see(k);
                more |= self.same_sum(n, k).map(|p| self.join(p)).is_some();
            }
        }
        self.toil(self.numbers.back.compares.len() as u64);
        for k in 0..self.numbers.back.compares.len() {
            let n = self.numbers.back.compares[k];
            if let Some(to) = self.form(n)
                && self.numbers.back.answered.insert(n)
            {
                more = true;
                self.answered(n, to);
            }
        }
        // (where the goal asks for a value, these come before the cases that could choose another)
        let due = self.of_numbers.needed_a_case
            || !(self.by_cases().is_empty() || self.call.takes_any_term(self.tc));
        Ok(more || due && self.settled_cases()?)
    }

    /// Joins arguments that are one sum, however it is arranged.
    fn one_sum(&mut self, call: N) -> bool {
        let mut more = false;
        for x in self.kids(call).to_vec() {
            let code = matches!(self.head(x), Head::Code(..)) && !self.is_seen(x);
            for x in if code { self.kids(x).to_vec() } else { vec![x] } {
                if self.is_a_number(x) {
                    self.numbers.back.arguments.insert(x);
                }
            }
            if self.summands(x).is_some_and(|it| !it.is_empty()) && self.is_seen(x) {
                let sum = self.lin(x);
                match self.numbers.back.sums.get(&sum).copied() {
                    None => self.numbers.back.sums.insert(sum, x),
                    Some(first) if self.same(first, x) => {}
                    Some(first) => {
                        let p = self.same_sum(first, x).expect("one sum");
                        self.join(p);
                        more = true;
                    }
                }
            }
        }
        more
    }

    fn answered(&mut self, n: N, to: N) {
        let Head::Con(c) = self.head(to) else { return };
        let by = [K::CompareLt, K::CompareEq, K::CompareGt][self.tc.m.con_ref(c).at as usize];
        let (a, b) = (self.kid(n, 0), self.kid(n, 1));
        let args = [self.term(a), self.term(b), self.explain(n, to)];
        if by == K::CompareEq {
            let p = self.by(by, &args, Of::Path(a, b));
            return self.join(p);
        }
        let (a, b) = if by == K::CompareLt { (a, b) } else { (b, a) };
        let (p, above) = (self.by(by, &args, Of::Untold), self.suc(a));
        self.know_an_order(above, b, p);
    }

    fn settled_cases(&mut self) -> Try<bool> {
        if self.numbers.back.looked_at.0 != self.way.depth.0 {
            (self.numbers.back.looked.0, self.numbers.back.looked_at) = (0, self.way.depth);
        }
        loop {
            let it = &self.numbers.back;
            let t = if let Some(&t) = it.ordered.get(it.ordered_looked.at()) {
                self.numbers.back.ordered_looked.0 += 1;
                t
            } else if let Some(&t) = self.by_cases().get(it.looked.at()) {
                self.numbers.back.looked.0 += 1;
                t
            } else {
                return Ok(false);
            };
            self.toil(1);
            let op = self.operation(t);
            if op == Some(K::Div) || !self.is_seen(t) || self.numbers.back.settled.contains(&t) {
                continue;
            }
            let (a, b) = (self.kid(t, 0), self.kid(t, 1));
            let (by, low, high) = match self.follows_le_flat(b, a)? {
                Some(by) => (by, b, a),
                None => match self.follows_le_flat(a, b)? {
                    Some(by) => (by, a, b),
                    None => continue,
                },
            };
            let (x, y) = match op {
                Some(K::Sub) if low == a => (t, self.numeral_term(&Int::ZERO)),
                Some(K::Sub) => (self.operate(K::Add, &[t, b]), a),
                Some(K::Min) => (t, low),
                _ => (t, high),
            };
            let case = usize::from((low == a) == (op == Some(K::Sub)));
            let p = self.by_a_law(t, 2 + case, Some(by), Of::Path(x, y));
            self.know_an_order(low, high, by);
            self.numbers.back.settled.insert(t);
            self.see_and_join(p);
            return Ok(true);
        }
    }

    /// A number that terms share if they are alike at the values, through so many layers of constructors.
    fn look(&mut self, n: N, layers: u32, all: &mut Looks) -> u32 {
        self.probe();
        kept!(all.of, (n, layers), {
            self.toil(1);
            // (working it out may come back to the same term)
            let (next, whole) = (all.known.len() as u32, Is::Class(self.root(n)));
            (all.of).insert((n, layers), *all.known.entry(whole).or_insert(next));
            let is = match self.inside(n, layers) {
                _ if self.is_a_number(n) => Is::Number(match &all.solved {
                    Some(it) => self.in_solved_form(n, it),
                    None => Lin::of(self.value(n)),
                }),
                Some((it, layers)) => self.by_parts(it, layers, all),
                None => Is::Class(self.root(n)),
            };
            let next = all.known.len() as u32;
            *all.known.entry(is).or_insert(next)
        })
    }

    fn by_parts(&mut self, n: N, layers: u32, all: &mut Looks) -> Is {
        let parts = self.kids(n).to_vec().into_iter();
        Is::Made(
            self.head(n),
            parts.map(|it| self.look(it, layers, all)).collect(),
        )
    }

    /// The term by whose parts this part of a call is compared, and the layers that are left there.
    fn inside(&mut self, n: N, layers: u32) -> Option<(N, u32)> {
        let less = match layers == ANY {
            true => Some(ANY),
            false => layers.checked_sub(1),
        };
        match self.head(n) {
            Head::Code(..) => return Some((n, less?)),
            Head::App if self.type_head(n).tag() == Tag::Pi => return Some((n, layers)),
            _ => {}
        }
        let form = self.form(n)?;
        let made = matches!(self.head(form), Head::Con(_) | Head::Rec(_));
        made.then_some((form, less?))
    }

    /// The leftmost two numbers at like places that are not the same.
    fn first_to_differ(&mut self, a: N, b: N, layers: u32) -> Option<(N, N)> {
        self.probe();
        self.toil(1);
        (0..self.kids(a).len()).find_map(|k| {
            let (x, y) = (self.kid(a, k), self.kid(b, k));
            if self.same(x, y) {
                None
            } else if self.is_a_number(x) {
                Some((x, y))
            } else {
                let ((x, layers), (y, _)) = (self.inside(x, layers)?, self.inside(y, layers)?);
                self.first_to_differ(x, y, layers)
            }
        })
    }

    /// For calls whose arguments the values make equal: an equation is proved and joined (`Ok`), or asked for as a split.
    /// Two numbers that need not be equal are first given other values, so that a split is made only where that fails.
    pub fn arguments_to_equate(&mut self) -> Try<Option<Result<(), Split>>> {
        let (mut kept, mut left) = (self.numbers.back.kept_apart.get().clone(), None);
        let mut todo = self.equal_arguments(None);
        // (if all are told apart the values have changed, and what waits on them is looked at again)
        let changed = (!todo.is_empty()).then_some(Ok(()));
        if !todo.is_empty() && self.by_the_equations()? {
            return Ok(changed);
        } else if !todo.is_empty() && !kept.is_empty() && !self.may_keep(&kept)? {
            kept.clear();
        }
        while left.is_none() && !todo.is_empty() {
            for (a, b) in todo {
                self.has_steps()?;
                if self.value(a) != self.value(b) {
                    continue;
                }
                let (began, keeps) = (
                    self.steps(),
                    kept.len() < KEPT || self.of_numbers.for_many < self.how.steps / FOR_MANY,
                );
                let told = match keeps {
                    true => self.told_apart(a, b, &mut kept)?,
                    false => Some(self.follows_eq(a, b)?),
                };
                self.of_numbers.for_many += u64::from(kept.len() > KEPT) * (self.steps() - began);
                match told {
                    Some(Some(p)) => {
                        self.join(p);
                        return Ok(Some(Ok(())));
                    }
                    Some(None) => left = left.or(Some(Err(Split::Equal(a, b)))),
                    None => self.numbers.back.kept_apart.set(kept.clone()),
                }
                if left.is_some() && !keeps {
                    break;
                }
            }
            todo = self.equal_arguments(None);
        }
        (left.or(changed)).map_or_else(|| self.factors_to_equate(true), |it| Ok(Some(it)))
