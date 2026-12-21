// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values at which the hypotheses hold and the goal fails, checked by the typing rules.
//!
//! A *trial* gives each variable a closed term of its type, guided by what the open case tells, and builds a refutation of the goal
//! at these terms. If the plain trials fail, small values are assumed for what stuck calls and products wait on, so that they compute.

use super::closed::{End, is_closed};
use super::courses::How;
use super::proof::V;
use super::read::quoted;
use super::says::Says;
use super::search::Goal;
use super::splits::Split;
use super::terms::{Head, N};
use super::trail::and_defaults;
use super::{Call, Search};
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use antt_values::moved::{Puts, Reach};
use antt_values::{Binder, ConId, Cx, DataId, Entry, Level, Map, Node, Set, Tag, Tm, Val, View};

/// The steps of the plain check: so many times those of the search, between the first two bounds; at the third it is cut off.
const TIMES: u64 = 4;
const SHARE: [u64; 3] = [30_000, 300_000, 500_000];
/// The steps for trials at other values, where they are cut off, and how many steps the call must have left for them.
const OTHERS: [u64; 3] = [120_000, 420_000, 840_000];
/// The steps of all checks ahead of the late means, beside an eighth of those that the search has taken.
const EARLY: u64 = 2_000;
/// The steps of a search for a closed proof; once failed ones have taken `IN_VAIN`, a trial makes no more.
const A_PROOF: u64 = 10_000;
const IN_VAIN: u64 = 1_000;
/// The steps that the trials at one state of the case have for seeking lists.
const LISTS: u64 = 8_000;
/// The greatest number at which a recursion is run, the longest list, and how deep constructors are guessed.
const RECURS: i128 = 12;
const LONGEST: usize = 64;
const GUESSED: u32 = 24;
/// How many trials one state of the case gets.
const TRIALS: usize = 10;

pub struct Checked {
    /// a closed value for each variable of the context in hand, by level; `NONE` for what a case has bound and has none
    pub values: Vec<Val>,
    /// the levels of variables that the text cannot name and that the failure involves
    pub unnamed: Vec<u32>,
}

pub enum Unchecked {
    NotFound,
    RanOn,
}

/// What guides the choice of a value.
#[derive(Clone, Copy)]
pub enum Hint {
    /// it stands for this term of the case
    Term(N),
    /// small, and as a rule another one for each number
    Nth(u32),
}

// A trial's *style*, a set of these, says how it chooses what the case does not tell.
/// Numbers and data are the least that serve, not all different.
const LEAST: u32 = 1;
/// Data starts from its second value, and so do records.
const FULL: u32 = 2;
/// A function gives at all other arguments what it gives at its first call.
const AS_THE_FIRST: u32 = 4;
/// What the case tells is passed over.
const BLIND: u32 = 8;
/// A type with elements has just one.
const ONE_ELEMENT: u32 = 16;
/// The arguments of `-`, `min` and `max` are those of the case's values, however large.
const MADE_UP: u32 = 32;
/// This bit and those above it, one for each type variable in the order of choice: the type has elements.
const INHABITED: u32 = 64;

#[derive(Clone, Copy)]
enum Given {
    Not,
    InHand,
    Is(Tm, Val),
}

pub struct Trial<'t, 'c, 'a, 'h> {
    pub s: &'t mut Search<'c, 'a, 'h>,
    pub empty: Cx,
    style: u32,
    /// the styles that would have changed a choice
    chosen: u32,
    until: u64,
    /// the steps that are left for seeking lists
    for_lists: u64,
    /// by level: the closed term and its type
    levels: Vec<Given>,
    classes: Map<N, Given>,
    puts: Puts,
    reach: Reach,
    /// values all of whose variables have been given
    walked: Set<Val>,
    /// a power or a shift is in sight
    powers: bool,
    /// for each proof that was split on: which case this is, and what it binds
    taken: Map<N, (usize, Vec<N>)>,
    /// pairs that have to differ
    apart: Vec<(N, N)>,
    /// the next value for a number of which the case tells nothing, for one on which a recursion waits, for records and for data
    next_number: Int,
    small: i128,
    records: u32,
    next_of: Map<DataId, u32>,
    guessed: u32,
    /// a stuck type has got no term, which other values will not mend
    stuck: bool,
    /// a record of which the case tells nothing has got no term
    unopened: bool,
    /// the steps of searches that failed
    in_vain: u64,
}

impl Search<'_, '_, '_> {
    /// Each variable of the context is a term in which nothing is open or still to come, and the part of the goal names no sealed
    /// constant or axiom.
    fn may_be_checked(&mut self, goal: Goal) -> bool {
        let tops = self.terms_of(goal.part);
        let all = self.all_within(&tops);
        if all.iter().any(|&n| matches!(self.head(n), Head::Const(..))) || self.types_are_equated()
        {
            return false;
        }
        let tc = &mut *self.tc;
        let all = tc.m.all_entries(self.cx);
        let odd = |it: &(Entry, Val, Val)| !matches!(it.0, Entry::Var | Entry::Let | Entry::Dead);
        let unknown = |l| tc.has_a_value_to_come(l);
        let odd = all.iter().any(odd) || (0..self.call.cx.depth).any(unknown);
        let blanks = tc.m.open_blanks() != [0; 2];
        let open = |it: &(Entry, Val, Val)| [it.1, it.2].map(|v| tc.m.first_open(v)) != [None; 2];
        !(odd || blanks && all.iter().any(open))
    }

    /// A fact is a path between types or families. Terms are then met at other types than their own.
    fn types_are_equated(&mut self) -> bool {
        Vec::from(&*self.facts.all).into_iter().any(|it| {
            let Says::Eq(a, _) = self.says(it.says) else {
                return false;
            };
            let mut end = self.type_head(a);
            while let Some((dom, pi)) = self.tc.term_pi(end) {
                end = self.end_at_a_variable(pi, dom);
            }
            self.force(end).as_universe().is_some()
        })
    }

    fn searched(&self) -> u64 {
        (self.steps() + self.how.steps).saturating_sub(self.until)
    }

    /// A short check, once on the way to a case. All such checks together take a small part of the search's steps.
    pub fn check_early(&mut self, goal: Goal) -> Option<Checked> {
        let (began, steps) = (self.steps(), EARLY + self.searched() / 8);
        let steps = steps.checked_sub(self.checked_early)?;
        let first = !std::mem::replace(&mut self.way.checked.0, true);
        (first && self.may_be_checked(goal)).then_some(())?;
        let found = self.cut_off(2 * steps, |s| s.trials(goal, began + steps, 2));
        self.checked_early += self.steps() - began;
        if let Some(Err(false)) = found {
            self.checked_early = u64::MAX;
        }
        found?.ok().map(|it| self.for_here(it))
    }

    /// The check of the case that is left open.
    pub fn check_values(&mut self, goal: Goal) -> Result<Checked, Unchecked> {
        if !self.may_be_checked(goal) {
            return Err(Unchecked::NotFound);
        }
        let began = self.steps();
        let steps = (TIMES * self.searched()).clamp(SHARE[0], SHARE[1]);
        let plain = self.cut_off(SHARE[2], |s| s.trials(goal, began + steps, TRIALS));
        let cheap = self.steps() - began < SHARE[0] && self.tc.room() >= OTHERS[2];
        match plain {
            None => Err(Unchecked::RanOn),
            Some(Ok(it)) => Ok(self.for_here(it)),
            Some(Err(true)) if cheap && !self.call.for_search => {
                let until = self.steps() + OTHERS[0];
                let found = self.cut_off(OTHERS[1], |s| s.at_other_values(goal, until));
                (found.flatten().map(|it| self.for_here(it))).ok_or(Unchecked::NotFound)
            }
            Some(Err(_)) => Err(Unchecked::NotFound),
        }
    }

    /// What `work` gives, unless it runs on or nests too deep. The case is put back.
    fn cut_off<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (mark, until, tries, used) = (self.mark(), self.until, self.tries, self.used);
        let steps = self.tc.for_a_step(steps);
        (self.until, self.tries) = (self.steps() + steps, tries + 1);
        let within = |s: &mut Self| crate::tc::within(s, |s| s.tc, steps, work);
        let done = crate::tc::not_too_deep(self, |s| s.tc, within);
        (self.until, self.tries, self.used) = (until, tries, used);
        self.back(&mark);
        done?
    }

    /// Keeps the values of the context in hand, which a trial may have extended.
    fn for_here(&self, mut it: Checked) -> Checked {
        it.values.truncate(self.cx.depth as usize);
        it
    }

    /// Runs trials one after the other, each new style differing where a trial has had to choose. `Err`: whether other values may serve.
    fn trials(&mut self, goal: Goal, until: u64, most: usize) -> Result<Checked, bool> {
        self.is_cheap_to_run().then_some(()).ok_or(true)?;
        let (mut styles, mut k) = (vec![0], 0);
        let mut for_lists = LISTS.min(until.saturating_sub(self.steps()) / 4);
        while let Some(&style) = styles.get(k).filter(|_| k < most) {
            let mut trial = Trial::new(self, goal, style, [until, for_lists]);
            if let Some(found) = trial.run(goal) {
                return Ok(found);
            }
            let chosen = trial.chosen;
            for_lists = trial.for_lists;
            let (stuck, unopened) = (trial.stuck, trial.unopened && style & BLIND == 0);
            if stuck || styles[0] != 0 || unopened && most < TRIALS {
                self.how.checks &= !stuck;
                return Err(false);
            } else if unopened {
                styles = vec![BLIND | LEAST; k + 2];
            }
            let (chosen, types) = (chosen | BLIND, chosen & !(INHABITED - 1));
            let first = [
                LEAST,
                FULL,
                AS_THE_FIRST,
                BLIND | LEAST,
                MADE_UP,
                types,
                ONE_ELEMENT,
            ];
            for it in first.into_iter().chain((0..8).map(|k| INHABITED << k)) {
                let idle = it & chosen == 0 || style & LEAST != 0 && it & (FULL | MADE_UP) != 0;
                if !(idle || styles.contains(&(style | it))) {
                    styles.push(style | it);
                }
            }
            k += 1;
        }
        Err(true)
    }

    /// No recursion waits on a large number, and no power is too long to write.
    fn is_cheap_to_run(&mut self) -> bool {
        (0..self.equal.seen.len()).all(|k| {
            let n = self.equal.seen[k];
            self.toil(1);
            let told = |s: &mut Self, n| s.told_value(n);
            if let Some(on) = self.recurs_on_a_number(n) {
                return told(self, on).is_none_or(|it| it <= Int::from(RECURS));
            }
            !self.may_be_long(n) || {
                let [base, by] = [0, 1].map(|k| told(self, self.kid(n, k)).unwrap_or(Int::ONE));
                !self.costs_too_much(self.operation(n) == Some(K::Pow), &base, &by)
            }
        })
    }

    fn recurs_on_a_number(&mut self, n: N) -> Option<N> {
        let stuck = matches!(self.head(n), Head::Elim(_)) && self.form(self.kid(n, 0)).is_none();
        let on = stuck.then(|| self.kid(n, 0))?;
        (self.is_a_number(on) && self.recurs(n)).then_some(on)
    }

    /// A power or a left shift.
    pub fn may_be_long(&self, n: N) -> bool {
        let Head::Op(d) = self.head(n) else {
            return false;
        };
        self.operation(n) == Some(K::Pow) || self.tc.name_of(d.0).ends_with("shift_left")
    }

    /// Trials with small values assumed for the lists on which calls wait, and for the numbers under products and recursions.
    fn at_other_values(&mut self, goal: Goal, until: u64) -> Option<Checked> {
        let (mut lists, mut factors, mut subjects, mut long) =
            (Vec::new(), Vec::new(), Vec::new(), false);
        for n in self.equal.seen.so_far() {
            long |= self.may_be_long(n);
            let unknown = |s: &Self, it: &N| s.form(*it).is_none();
            if let Some(on) = self.recurs_on_a_number(n) {
                subjects.push(self.root(on));
            } else if matches!(self.head(n), Head::Elim(_)) && unknown(self, &self.kid(n, 0)) {
                lists.push(self.root(self.kid(n, 0)));
            } else if self.operation(n) == Some(K::Mul)
                && self.kids(n).iter().all(|&it| self.numeral(it).is_none())
            {
                factors.extend(
                    (self.kids(n).iter().filter(|it| unknown(self, it))).map(|&it| self.root(it)),
                );
            }
        }
        if long || !subjects.is_empty() {
            factors.clear();
        }
        let (at_bounds, numbers) = (!factors.is_empty(), [factors, subjects].concat());
        let sizes = [Some(2), Some(1), Some(0), Some(3), None];
        sizes
            .into_iter()
            .filter(|it| !(lists.is_empty() && numbers.is_empty()) && (at_bounds || it.is_some()))
            .find_map(|size| {
                let mark = self.mark();
                let found = self
                    .assume_values(&lists, (&numbers, at_bounds), size)
                    .and_then(|()| self.trials(goal, until, TRIALS / 2).ok());
                self.back(&mark);
                found
            })
    }

    /// `size`: the length of the lists, and what the numbers exceed; with none, the numbers are at their greatest. The proofs of what
    /// is assumed are made up, and no term is written from them. Only factors may be large.
    fn assume_values(
        &mut self,
        lists: &[N],
        (numbers, factors): (&[N], bool),
        size: Option<u32>,
    ) -> Option<()> {
        for &n in numbers {
            let least = match size {
                Some(it) => Some(Int::from(i128::from(it) + 1)),
                None => self.greatest(n).ok()?,
            };
            let Some(least) = least.filter(|_| self.form(n).is_none()) else {
                continue;
            };
            let (mark, least) = (self.mark(), self.numeral_term(&least));
            let assumed = self.term(least);
            self.see(least);
            self.know_an_order(least, n, assumed);
            if self.settle().is_err() || self.clash().is_some() {
                self.back(&mark);
            }
        }
        for &n in numbers {
            if let (None, Some(value)) = (self.form(n), self.told_value(n)) {
                (factors || value <= Int::from(RECURS)).then_some(())?;
                let value = self.numeral_term(&value);
                self.assume_equal(n, value)?;
            }
        }
        for &n in lists {
            let ty = self.type_head(n);
            if let (None, Some(size), true) = (self.form(n), size, self.is_a_leaf(n))
                && let Some(it) = self.a_list_of_numbers(ty, size)
            {
                let (mark, it) = (self.mark(), self.read(it, ty));
                if self.assume_equal(n, it).is_none() {
                    self.back(&mark);
                }
            }
        }
        Some(())
    }

    fn assume_equal(&mut self, n: N, value: N) -> Option<()> {
        let assumed = self.converts(n, value);
        self.see(value);
        self.join(assumed);
        (self.settle().is_ok() && self.clash().is_none()).then_some(())
    }

    /// For a type of lists: the constructor with no field, the other one, and the place of the rest among its fields.
    fn as_lists(&mut self, ty: Val) -> Option<(ConId, ConId, usize)> {
        let (data, _) = self.data_of(ty)?;
        let ([a, b], true) = (
            &data.info().cons[..],
            data.info().plain && data.sorts.len() == 1,
        ) else {
            return None;
        };
        let (swapped, first) = (!a.fields.is_empty(), data.first_con.0);
        let (end, more) = if swapped { (b, a) } else { (a, b) };
        let mut recs =
            (more.recs.iter().enumerate()).filter_map(|(k, it)| Some((k, it.as_ref()?.doms)));
        let ((rest, 0), None, true) = (recs.next()?, recs.next(), end.fields.is_empty()) else {
            return None;
        };
        let [end, more] = [swapped, !swapped].map(|second| ConId(first + u32::from(second)));
        (more != self.kit.suc).then_some((end, more, rest))
    }

    /// `size - 1 ∷ … ∷ 0 ∷ []`, if the elements are numbers.
    fn a_list_of_numbers(&mut self, ty: Val, size: u32) -> Option<Val> {
        let (end, more, rest) = self.as_lists(ty)?;
        let (m, nat) = (&mut *self.tc.m, self.kit.nat.0);
        let (at, fields) = (m.con_ref(more).at, m.con_ref(more).fields as usize);
        let plain = !m.con_of(more).3.dependent.contains(&true);
        let a_number = |k| {
            let its = m.entry_type(ty, at, k, |_, _| Val::STAR);
            let its = m.force(its);
            matches!(m.view(its), View::Data(d, ..) if d == nat)
        };
        (plain && (0..fields).filter(|&k| k != rest).all(a_number)).then_some(())?;
        let first = m.con_value(end, &[]);
        Some((0..size).fold(first, |list, n| {
            let each = |k| if k == rest { list } else { Val::nat(n.into()) };
            m.con_value(more, &Vec::from_iter((0..fields).map(each)))
        }))
    }

    /// A variable, under applications and projections alone.
    fn is_a_leaf(&self, mut n: N) -> bool {
        while matches!(self.head(n), Head::App | Head::Proj(_)) {
            n = self.kid(n, 0);
        }
        matches!(self.head(n), Head::Var(..))
    }
}

impl<'t, 'c, 'a, 'h> Trial<'t, 'c, 'a, 'h> {
    fn new(
        s: &'t mut Search<'c, 'a, 'h>,
        goal: Goal,
        style: u32,
        [until, for_lists]: [u64; 2],
    ) -> Self {
        let mut apart = Vec::from_iter(s.denied().iter().map(|it| (it.0, it.1)));
        if let Says::Eq(a, b) = s.says(goal.part) {
            apart.push((a, b));
        }
        let mut taken = Map::default();
        for step in s.way.path.so_far() {
            if let Split::Sum(says, by) | Split::Family(says, by) = step.of
                && let Some(whole) = s.value_at_hand(by)
            {
                let (whole, vars) = (s.read(whole, s.ty(says)), step.vars.iter());
                let vars = vars.map(|&x| (s.proofs.var(x).val, s.proofs.var(x).ty));
                let vars = Vec::from_iter(vars)
                    .into_iter()
                    .map(|(x, ty)| s.read(x, ty));
                taken.insert(whole, (step.k, vars.collect()));
            }
        }
        let (mut next_number, mut powers) = (Int::ZERO, false);
        for n in s.equal.seen.so_far() {
            powers |= s.may_be_long(n);
            if let Some(it) = s.told_value(n).filter(|it| it.bits() <= 16) {
                next_number = next_number.max(&it + &Int::ONE);
            }
        }
        let (empty, records) = (Cx::empty(s.call.cx.env.lv), (style & FULL != 0).into());
        let levels = vec![Given::Not; s.cx.depth as usize];
        and_defaults! {
            Trial { empty, levels, s, style, until, for_lists, taken, powers, apart, next_number, records, }
            chosen classes puts reach walked small next_of guessed stuck unopened in_vain
        }
    }

    fn is(&self, style: u32) -> bool {
        self.style & style != 0
    }

    pub fn has_steps(&self) -> Option<()> {
        (self.s.steps() <= self.until).then_some(())
    }

    pub fn eval(&mut self, t: Tm) -> Val {
        self.s.tc.m.later_in(self.empty.env, t)
    }

    fn run(&mut self, goal: Goal) -> Option<Checked> {
        // (a large record is the likeliest to get no value)
        let (call, binders, cx) = (self.s.call, self.s.way.bound.so_far(), self.s.cx);
        for l in 0..call.cx.depth {
            let ty = self.s.tc.m.type_at(cx, l);
            let (head, value) = (self.force(ty), self.s.tc.m.value_at(cx, l));
            if self.s.is_a_record(head) && !self.s.in_type_0(head) && self.closed(value).is_none() {
                self.unopened = true;
                return None;
            }
        }
        let given = |it: &Self, l: &u32| matches!(it.levels[*l as usize], Given::Is(..));
        let before = Vec::from_iter((0..call.cx.depth).filter(|l| given(self, l)));
        // (the part that is open tells soonest whether the values serve)
        let part = self.s.ty(goal.part);
        if !self.is(BLIND) {
            self.refuted(part, &[])?;
        }
        let known = [&self.s.tc.written, &self.s.tc.reach, &before];
        let unnamed = |l: &u32| given(self, l) && !known.iter().any(|it| it.contains(l));
        let unnamed = (0..call.cx.depth).filter(unnamed).collect();
        let no = self.refuted(call.goal, &binders)?;
        let mut values = Vec::new();
        for l in 0..cx.depth {
            let needed = l < call.cx.depth;
            let value = self.s.tc.m.value_at(cx, l);
            values.push(match self.s.tc.m.entry_at(cx, l) {
                Entry::Dead => Val::NONE,
                // (what is out of sight assumes nothing)
                _ if !self.s.tc.in_sight(l) => Val::NONE,
                _ => self.closed(value).or((!needed).then_some(Val::NONE))?,
            });
        }
        ((self.s.tc.check_what_is_made(no.0, no.1, self.s.kit.absurd)).ok())
            .map(|()| Checked { values, unnamed })
    }

    /// A proof of ⊥, under a variable of the type at the values.
    fn refuted(&mut self, ty: Val, binders: &[V]) -> Option<(Cx, Tm)> {
        let ty = self.closed(ty)?;
        let cx = self.s.tc.m.assume_so(self.empty, ty, false).0;
        let it = self.mk(Node::Var(0));
        Some((cx, self.against(cx, it, ty, binders)?))
    }

    /// The value with closed values for its variables, which are chosen as they are met.
    fn closed(&mut self, v: Val) -> Option<Val> {
        Some(self.at_the_values(v, true)?).filter(|&it| is_closed(it))
    }

    /// The same; if not `whole`, a variable that has no value stays.
    fn at_the_values(&mut self, v: Val, whole: bool) -> Option<Val> {
        let (mut work, mut met, mut all) = (vec![v], Set::default(), Vec::new());
        while let Some(v) = work.pop() {
            if is_closed(v) || self.walked.contains(&v) || !met.insert(v) {
                continue;
            }
            all.extend(whole.then_some(v));
            self.s.toil(1);
            match v.tag() {
                Tag::Var => (self.level(self.s.tc.m.aux(v)).is_some() || !whole).then_some(())?,
                _ => work.extend(self.s.tc.m.parts(v).iter().rev()),
            }
        }
        all.into_iter().for_each(|it| _ = self.walked.insert(it));
        Some(self.s.tc.m.put(v, &mut self.puts, &mut self.reach))
    }

    /// The term for the variable of this level, which has been checked, and its type.
    fn level(&mut self, l: u32) -> Option<(Tm, Val)> {
        self.s.descend();
        match *self.levels.get(l as usize)? {
            Given::Is(t, ty) => return Some((t, ty)),
            Given::InHand => return None,
            Given::Not => self.levels[l as usize] = Given::InHand,
        }
        let x = self.s.tc.m.value_at(self.s.cx, l);
        let ty = self.s.tc.m.type_at(self.s.cx, l);
        let before = (
            std::mem::take(&mut self.stuck),
            std::mem::take(&mut self.unopened),
        );
        let given = (x.tag() == Tag::Var).then_some(()).and_then(|()| {
            let (closed, hint) = (self.closed(ty)?, self.s.read(x, ty));
            let t = self.value(closed, Hint::Term(hint))?;
            self.s.tc.check_what_is_made(self.empty, t, closed).ok()?;
            let value = self.eval(t);
            self.puts.add(self.s.tc.m, x, value);
            Some((t, closed))
        });
        self.stuck = before.0 || self.stuck && given.is_none();
        self.unopened = before.1 || self.unopened && given.is_none();
        self.levels[l as usize] = given.map_or(Given::Not, |it| Given::Is(it.0, it.1));
        given
    }

    /// The term for a binder of the goal, if it has this type.
    pub fn of_a_binder(&mut self, x: V, ty: Val) -> Option<Tm> {
        let (t, its) = self.level(self.s.proofs.var(x).level)?;
