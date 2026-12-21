// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instances that no key brings: those for which the form of the goal or a pair of terms asks, and those at chosen numbers.

use super::chosen::key;
use super::facts::From;
use super::keys::{Fit, Instance, Key, Lemma};
use super::matching::{Lets, Top};
use super::proof::{Of, P};
use super::says::{Predicate, Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Head, N};
use super::told::OrBroken;
use super::trail::{Flag, Number, Once, kept, undone};
use super::{Search, Try};
use crate::int::Int;
use crate::matcher::{Binds, Key as Named, Vars};
use crate::omega::kit::K;
use antt_values::data::any_node;
use antt_values::{Node, Set, View};
use std::rc::Rc;

/// The steps of a try to close an equation as a whole.
const WHOLE: u64 = 20_000;
/// How many statements and terms are looked through for the name of a record.
const LOOKED_AT: usize = 4_000;
/// How many records deep the ends of laws are looked into for a record.
const INSIDE_LAWS: u32 = 3;

/// How many fits are taken where the goal's form asks.
const WAYS: usize = 2;
/// The steps in which to match a lemma's end with a goal as both compute.
const A_LOOK: u64 = 5_000;
/// At chosen numbers: the most variables and tuples, the greatest numeral, and the bound under which each number is tried.
const VARIABLES: usize = 3;
const TUPLES: usize = 12;
const NUMERAL: i128 = 16;
const EACH: i128 = 8;

undone! {
    pub struct Asked {
        by_a_goal: Once<(u32, St, u64)>,
        /// with the depth of the case
        for_a_pair: Once<(u32, St, u64)>,
        equal: Once<(u32, N, N, u64)>,
        at_numbers: Once<u32>,
        read_at: Once<(u32, N)>,
        /// how many terms in sight have been filed by their arguments
        filed: Number,
        /// a premise of a lemma on equal terms is being proved: only what is wanted equal or denied is asked for
        inside: Flag,
    }
}

impl Search<'_, '_, '_> {
    pub(super) fn may_be_asked_for(&mut self, it: &Lemma) -> bool {
        self.ends_in_an_equation(it).is_some()
            || self.bounds_a_call(it).is_some()
            || self.says(it.end) == Says::Record
    }

    /// For an end `x ≡ y` or `c ≡ x` that is not of numbers, with `c` a variable of the context: its sides.
    fn ends_in_an_equation(&mut self, it: &Lemma) -> Option<(N, N)> {
        let Says::Eq(a, b) = self.says(it.end) else {
            return None;
        };
        let hole = |n| self.place(it, n).is_some();
        let bare = |n| hole(n) || matches!(self.head(n), Head::Var(..));
        (bare(a) && bare(b) && (hole(a) || hole(b)) && !self.is_a_number(a)).then_some((a, b))
    }

    /// For an end `f x ≤ y` or `y ≤ f x`: on which side `y` stands, its place, and the other side.
    fn bounds_a_call(&mut self, it: &Lemma) -> Option<(usize, usize, N)> {
        let Says::Le(a, b) = self.says(it.end) else {
            return None;
        };
        let (side, y, call) = match (self.place(it, a), self.place(it, b)) {
            (None, Some(y)) => (1, y, a),
            (Some(y), None) => (0, y, b),
            _ => return None,
        };
        let names_it = self.holes_in(call).iter().any(|h| h.1 == it.args[y].hole);
        (self.node(call).holes && !names_it).then_some((side, y, call))
    }

    /// Takes lemmas that bound a call by a variable, at a goal that bounds such a call.
    pub fn asked_by_an_order(&mut self, goal: Goal) -> Try<bool> {
        let orders = match self.says(goal.part) {
            Says::Le(a, b) => vec![[a, b]],
            Says::Eq(a, b) if self.is_a_number(a) => vec![[a, b], [b, a]],
            _ => return Ok(false),
        };
        let mut some = false;
        for it in self.lemmas.all.so_far() {
            let asks = self.bounds_a_call(&it);
            let Some((side, y, call)) = asks.filter(|_| {
                self.lemmas
                    .asked
                    .by_a_goal
                    .insert((it.number, goal.part, 0))
            }) else {
                continue;
            };
            let mut sides = orders.clone();
            while let Some(both) = sides.pop() {
                let mut from = vec![None; it.args.len()];
                from[y] = Some(both[side]);
                let at = both[1 - side];
                for terms in self.fits(&it, (call, at), from, (Lets::default(), WAYS))? {
                    let (key, fit) = (key(0, &[call]), Fit::new(terms, &[at]));
                    some |= self.take(&it, &key, &fit, false)? == Some(true);
                }
                sides.extend(self.less_the_same(both));
            }
        }
        Ok(some)
    }

    /// From `a + 1` and `b + 1`: `a` and `b`. From `a + 1` and what is known to be 9: `a` and 8.
    fn less_the_same(&mut self, both: [N; 2]) -> Option<[N; 2]> {
        let added = both.map(|n| match self.head(n) {
            Head::Suc => Some(Int::ONE),
            _ if self.operation(n) == Some(K::Add) => self.numeral(self.kid(n, 1)).cloned(),
            _ => None,
        });
        let by = added[0].clone().or(added[1].clone())?;
        let less = |s: &mut Self, k: usize| match &added[k] {
            Some(its) => (*its == by).then(|| s.kid(both[k], 0)),
            None => {
                let whole = s.numeral(s.form(both[k])?).filter(|it| **it >= by)?;
                Some(s.numeral_term(&(whole - &by)))
            }
        };
        Some([less(self, 0)?, less(self, 1)?])
    }

    /// Takes lemmas that end in an equation of variables, at pairs that are wanted equal, that a premise equates or a fact denies, or
    /// that are the last arguments of one function.
    pub fn asked_by_equal_terms(&mut self) -> Try<bool> {
        let (mut pairs, means) = (antt_values::Map::default(), self.epoch());
        for it in self.lemmas.all.so_far() {
            let Some((x, y)) = self.ends_in_an_equation(&it) else {
                continue;
            };
            let wanted = self.top_of_type(x);
            if wanted.is_some_and(|it| self.join_what_precedes(it)) {
                return Ok(true);
            }
            let pairs = pairs.entry(wanted);
            for (a, b) in pairs.or_insert_with(|| self.may_be_equated(wanted)).clone() {
                self.has_steps()?;
                if wanted.is_some() && self.top_of_type(a) != wanted {
                    continue;
                }
                let fits = |s: &Self, p, n| s.place(&it, p).is_some() || s.same(p, n);
                let mut terms = vec![None; it.args.len()];
                for (p, n) in [(x, a), (y, b)] {
                    if let Some(k) = self.place(&it, p) {
                        terms[k] = Some(n);
                    }
                }
                if !(fits(self, x, a)
                    && fits(self, y, b)
                    && self.may_be_proved(&it, &terms)
                    && self.lemmas.asked.equal.insert((it.number, a, b, means)))
                {
                    continue;
                }
                for one in self.instances_at(&it, &Key::default(), &Fit::new(terms, &[]))? {
                    let outer = std::mem::replace(&mut self.lemmas.asked.inside.0, true);
                    let found = self.with_premises_as_goals(&one);
                    self.lemmas.asked.inside.0 = outer;
                    if let Some((says, by)) = found? {
                        self.know(says, by, From::Instance)?;
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// A premise that is a match on a variable needs a fact that fits it; values with fields are asked for by their fields.
    fn may_be_proved(&mut self, it: &Lemma, terms: &[Option<N>]) -> bool {
        it.premises().all(|p| {
            let ty = (self.says(p) == Says::Opaque).then(|| self.type_term(p));
            let waits = |s: &Self, f| {
                matches!(s.head(f), Head::Elim(_)) && s.place(it, s.kid(f, 0)).is_some()
            };
            ty.filter(|&ty| waits(self, self.spine(ty).0))
                .is_none_or(|ty| {
                    let top = self.top(ty);
                    let all = self.in_sight_at(top).to_vec();
                    let how = (Lets::default(), 1);
                    let fits = |s: &mut Self, n| s.fits(it, (ty, n), terms.to_vec(), how);
                    (all.into_iter())
                        .any(|n| self.is_held(n) && fits(self, n).is_ok_and(|it| !it.is_empty()))
                })
        })
    }

    /// The top of its type, unless that is a hole, a match or a projection.
    fn top_of_type(&mut self, n: N) -> Option<Top> {
        let ty = self.type_of(n).some()?;
        let ty = self.read(ty, antt_values::Val::NONE);
        let head = self.head(self.spine(ty).0);
        (!matches!(head, Head::Hole(_) | Head::Elim(_) | Head::Proj(_))).then(|| self.top(ty))
    }

    /// Among calls whose last arguments have such a type and that differ before them in code alone, joins what converts.
    fn join_what_precedes(&mut self, wanted: Top) -> bool {
        let (mut under, mut some) = (antt_values::Map::<Top, Vec<N>>::default(), false);
        for n in self.calls_that_end_in(Some(wanted)) {
            if self.top_of_type(self.kid(n, 1)) != Some(wanted) {
                continue;
            }
            let f = self.kid(n, 0);
            let others = under.entry(self.top(f)).or_default();
            for &g in others.iter() {
                let mut both = self.spine(f).1.into_iter().zip(self.spine(g).1);
                let near = both.all(|(a, b)| self.same(a, b) || self.is_code(a) && self.is_code(b));
                if near && !self.same(f, g) && self.lemmas.asked.equal.insert((u32::MAX, f, g, 0)) {
                    some |= self.join_if_they_convert(f, g);
                }
            }
            self.toil(others.len() as u64);
            others.push(f);
        }
        some
    }

    /// The applications in sight; given the top of a type, those whose argument is no number and may have such a type.
    fn calls_that_end_in(&mut self, wanted: Option<Top>) -> Vec<N> {
        let new = self.lemmas.asked.filed.at()..self.equal.seen.len();
        self.lemmas.asked.filed.0 = new.end as u64;
        self.toil(new.len() as u64 / 8);
        for k in new {
            let n = self.equal.seen[k];
            if self.head(n) == Head::App && self.of_lemmas.filed.insert(n) {
                let x = self.kid(n, 1);
                let built = matches!(self.head(x), Head::Con(_) | Head::Rec(_));
                let top = if built { None } else { self.top_of_type(x) };
                if !self.is_a_number(x) {
                    self.of_lemmas.by_argument.entry(top).or_default().push(n);
                }
            }
        }
        let under = |top| self.of_lemmas.by_argument.get(&top).into_iter().flatten();
        let mut all = match wanted {
            Some(_) => Vec::from_iter(under(wanted).chain(under(None)).copied()),
            None => self.equal.seen.so_far(),
        };
        self.toil(all.len() as u64);
        all.retain(|&n| self.is_seen(n) && self.head(n) == Head::App);
        all
    }

    fn may_be_equated(&mut self, wanted: Option<Top>) -> Vec<(N, N)> {
        let mut all = self.sought.wanted.all().to_vec();
        let inside = self.lemmas.asked.inside.0;
        all.extend(if inside {
            Vec::new()
        } else {
            self.equations_asked()
        });
        all.extend(self.denied().iter().map(|it| (it.0, it.1)));
        let mut under = antt_values::Map::<N, Vec<N>>::default();
        for n in if inside {
            Vec::new()
        } else {
            self.calls_that_end_in(wanted)
        } {
            if !self.is_a_number(self.kid(n, 1)) {
                let others = under.entry(self.root(self.kid(n, 0))).or_default();
                let b = self.kid(n, 1);
                all.extend(others.iter().map(|&a| (a, b)));
                others.push(b);
                let pairs = others.len() as u64;
                self.toil(pairs / 4);
            }
        }
        // (and the fields in which two such values differ)
        let (mut k, mut met) = (0, antt_values::Set::default());
        all.retain(|&(a, b)| !self.same(a, b) && met.insert((a, b)));
        while let Some(&(a, b)) = all.get(k) {
            let fields = self.like_fields(a, b).into_iter().flatten();
            all.extend(fields.filter(|&(a, b)| !self.same(a, b) && met.insert((a, b))));
            k += 1;
        }
        self.toil(all.len() as u64);
        all.retain(|&(a, _)| !self.is_a_number(a));
        all
    }

    /// What the instance ends in, if each premise is proved as a goal of its own.
    fn with_premises_as_goals(&mut self, it: &Instance) -> Try<Option<(St, P)>> {
        let (mut ty, mut args) = (it.ty, Vec::new());
        for term in &it.terms {
            let (dom, pi) = self.tc.term_pi(ty).expect("an argument");
            let p = match *term {
                Some(v) => self.val(v, dom),
                None => {
                    let premise = self.stated(dom);
                    let outer = std::mem::replace(&mut self.premises.of_an_ask.0, true);
                    let found = (self.with_tries(premise)).and_then(|it| {
                        it.map_or_else(|_| self.as_a_goal(premise), |p| Ok(Some(p)))
                    });
                    self.premises.of_an_ask.0 = outer;
                    let Some(p) = found? else {
                        return Ok(None);
                    };
                    p
                }
            };
            let named = term.is_some() || self.tc.mentions_its_variable(pi);
            let v = match named {
                true => self.as_value(p, dom),
                false => antt_values::Val::STAR,
            };
            args.push(if named { self.val(v, dom) } else { p });
            ty = self.tc.m.pi_cod(pi, v);
        }
        self.note_applied(it.lemma);
        Ok(Some((
            self.stated(ty),
            self.app(it.head, &args, Of::Type(ty)),
        )))
    }

    /// The lemmas in use, and the functions at hand that have yet to come into use.
    fn in_use_or_at_hand(&mut self) -> Try<Vec<Rc<Lemma>>> {
        let mut all = self.lemmas.all.so_far();
        for it in self.facts.functions.so_far().into_iter().rev() {
            let read = match self.ground {
                true => None,
                false => self.as_a_lemma(it)?,
            };
            all.extend(read.filter(|it| all.iter().all(|had| had.number != it.number)));
            self.toil(all.len() as u64 / 32);
        }
        Ok(all)
    }

    /// A proof from a lemma that ends in a dependent record of this type: one in use, or also a function `at_hand`.
    pub fn a_pair_from_a_lemma(&mut self, goal: St, at_hand: bool) -> Try<Option<P>> {
        let since = self.breaks();
        // (what was broken off is tried again)
        let turn = self
            .of_witnesses
            .pairs_owed
            .get(&goal)
            .copied()
            .unwrap_or(0);
        let all = match at_hand {
            true => self.in_use_or_at_hand()?,
            false => self.lemmas.all.so_far(),
        };
        for it in all {
            if self.says(it.end) != Says::Record
                || !(self.lemmas.asked.for_a_pair).insert((
                    it.number,
                    goal,
                    self.way.depth.0 | turn << 32,
                ))
            {
                continue;
            }
            let (end, at) = (self.type_term(it.end), self.type_term(goal));
            self.add(at);
            let mut ways = self.fits(
                &it,
                (end, at),
                vec![None; it.args.len()],
                (Lets::default(), WAYS),
            )?;
            if ways.is_empty() {
                ways.extend(self.as_both_compute(&it, goal));
            }
            let key = key(0, &[end]);
            for terms in ways {
                for one in self.instances_at(&it, &key, &Fit::new(terms, &[at]))? {
                    let Some((says, by)) = self.with_premises_as_goals(&one)? else {
                        if self.may_choose_on(since) {
                            continue;
                        }
                        self.of_witnesses.pairs_owed.insert(goal, turn + 1);
                        return Ok(None);
                    };
                    if self.one_type(self.ty(says), self.ty(goal)) {
                        return Ok(Some(by));
                    }
                    self.know(says, by, From::Instance)?;
                    self.follow()?;
                    if let found @ Some(_) = self.at_hand(goal) {
                        return Ok(found);
                    }
                }
            }
        }
        Ok(None)
    }

    /// The terms at which the lemma's end is the goal, once both are computed.
    fn as_both_compute(&mut self, it: &Lemma, goal: St) -> Option<Vec<Option<N>>> {
        let (cx, both, mut notes) = (self.cx, (self.ty(it.end), self.ty(goal)), Binds::default());
        let vars = Vars::new(&it.vars, &it.levels, true);
        let fits = |tc: &mut crate::Tc| {
            tc.instance(cx, vars, both, &mut notes)
                && tc.read_on(cx, vars, both, &mut notes).is_some()
        };
        (self.tc.a_look(A_LOOK, fits).or_broken(&self.broken)?
            && notes
