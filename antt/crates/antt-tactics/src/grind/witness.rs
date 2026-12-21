// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values for the fields of a goal that later fields name: those that the later fields tell, then guesses from a short list.

use super::facts::From;
use super::matching::Top;
use super::proof::{Of, P, Pf};
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Head, N};
use super::told::{Count, Outside};
use super::trail::kept;
use super::trail::{Flag, Number, Once, Table, undone};
use super::{Search, Stop, Try, plain};
use crate::int::Int;
use crate::omega::kit::K;
use antt_values::cube::FIELDS;
use antt_values::{Map, Set, Val, View};
use std::rc::Rc;

/// The steps for values before lemmas are taken, before the first split, and for the rest after a constant such as `0` or `[]`.
const SHARES: [u64; 3] = [40_000, 300_000, 3_000];
/// How many candidates are taken from what is in sight, and how many constructors a type may have whose constants are tried.
const CANDIDATES: usize = 6;
/// No greater numeral is tried; under a bound up to `FEW` each number is.
const SMALL: i128 = 16;
const FEW: i128 = 8;
/// How deep later fields are looked into.
const DEEP: u32 = 8;

/// The least share for values in the try of a premise, so that the shares of records inside records do not dwindle.
const LEAST: u64 = 8_000;

undone! {
    pub struct Witnesses {
        /// for each record that is a goal, the first fields, which need no guess
        begun: Table<St, Filled>,
        /// the records that are sought whole before they are built
        whole: Once<St>,
        /// the tries made, each with how much was known if it is made again when more is
        tried: Once<(St, Moment, u64, u64)>,
        /// the equations that are being proved by their fields
        pub by_fields: Once<(N, N)>,
        /// the records at hand stay shut
        pub unopened: Flag,
        /// but for those that the goal binds
        pub but_the_goals: Flag,
        /// what follows a constant has to be immediate, so only constants are tried, and nothing is sought whole but by its name
        pub brief: Flag,
        /// the records that have such a constant
        after_a_constant: Once<St>,
        /// a declared record is sought as it stands
        pub by_name: Flag,
        /// what the types of records that are goals hold
        held: Once<Val>,
        /// a premise is being proved, or what a truncation holds, so any value serves; the try to come is for a side of the goal
        pub free: Flag,
        pub for_the_goal: Flag,
        /// a stuck goal that has computed is not taken apart
        pub stays: Flag,
        /// how far the functions at hand have been gone through, where all implications come in together
        pub implications: Number,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Hash)]
pub enum Moment {
    BeforeLemmas,
    BeforeSplits,
    AtADeadEnd,
    /// numbers at the bounds that later fields set
    AtBounds,
    /// numbers that solve an equation, and successors
    Solved,
}

/// The first fields of a record.
#[derive(Clone, Default)]
struct Filled {
    values: Vec<Val>,
    proofs: Vec<P>,
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    /// for a record type, a hole for each field that a later field names, else `NONE`
    holes: Map<St, Rc<[Val]>>,
    pub inside: Map<St, Inside>,
    /// the steps that `still_whole` has taken in vain
    pub stayed: u64,
    /// for a function, the head of the stuck type in which it ends
    pub ends: Map<St, Option<Top>>,
    /// orders and equations that were proved as goals
    pub proved: Map<St, P>,
    /// values at which the rest was not proved, and fields that stayed open, with the context and how much was known
    failed: Set<(St, Vec<Val>, Val, u64)>,
    /// for a record and its first values, the candidate whose try was broken off, which goes first until it has been tried to the end
    owed: Map<(St, Vec<Val>), N>,
    /// for a record, how often a lemma's try at it was broken off
    pub pairs_owed: Map<St, u64>,
    /// the same as `owed` where a later one may be taken, of which a note then tells
    passed: Map<(St, Vec<Val>), N>,
}

/// What a part of the goal holds, through records and the ends of functions.
#[derive(Clone, Copy, Default)]
pub struct Inside {
    pub a_value: bool,
    /// a function that binds a variable, or a named predicate
    pub a_law: bool,
    /// one or the other, also in a premise or in a side of a sum
    pub further_in: bool,
}

/// A statement in a later field, and whether it has to hold: it stands under records alone.
type Later = (St, bool);

enum Field {
    Proved,
    /// an element of a stuck type or a family, on which later fields depend
    Element,
    Value,
}

impl Search<'_, '_, '_> {
    /// A record in which a field names another, or that cannot be built.
    pub fn with_values_for_fields(&mut self, goal: Goal) -> Try<P> {
        let it = goal.is;
        if self.is_shut(it) {
            return self.sought_whole(goal);
        }
        let proved = self.begins_with_a_proof(it)?;
        let first = proved && (self.names_a_call(it) || self.may_come_whole(it, true));
        let since = self.breaks();
        if first && let Ok(p) = self.whole_or_built(goal) {
            return Ok(p);
        } else if first && self.held_inside(it).a_value {
            self.chooses_on(since)?;
        }
        match self.fill(it, Filled::default(), None) {
            Ok(Ok(p)) => Ok(p),
            Ok(Err(begun)) => {
                self.witnesses.begun.insert(it, begun);
                self.wants_an_element(it);
                self.note_what_the_type_holds(it);
                self.see_fields_that_force(it);
                self.see_statement(it);
                self.close(goal)
            }
            Err(no) if proved && !first && !no.is_final() && self.may_come_whole(it, false) => {
                if self.held_inside(it).a_value {
                    self.chooses_on(since)?;
                }
                self.whole_or_built(goal).or(Err(no))
            }
            Err(no) => Err(no),
        }
    }

    /// The values of the variables that the record type names are known to congruence, and may tell a value as the other side of an
    /// equation; the text under its binders may not.
    fn note_what_the_type_holds(&mut self, it: St) {
        let head = self.former(it);
        for v in self.tc.m.parts(head).from(1).to_vec() {
            let it = self.force(v);
            self.witnesses.held.insert(it);
            if !self.ground && it.neutral() {
                let n = self.read(v, Val::NONE);
                self.add(n);
            }
        }
    }

    /// A field that a later equation holds against a constructor's value is in sight, so that its form is found out.
    fn see_fields_that_force(&mut self, it: St) {
        let done = self.witnesses.begun.get(&it).cloned().unwrap_or_default();
        let next = self.holes(it)[done.values.len()];
        for (it, firm) in self.later(it, &done.values, next) {
            if let (Says::Eq(a, b), true) = (self.says(it), firm) {
                let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
                if let (Head::Con(_), Head::Proj(_), false) =
                    (self.head(p), self.head(t), self.node(t).holes)
                {
                    self.see(t);
                }
            }
        }
    }

    /// Seeks the record whole, then builds it, on half of the steps that are left.
    fn whole_or_built(&mut self, goal: Goal) -> Try<P> {
        let half = self.until.saturating_sub(self.steps()) / 2;
        self.a_try(half, |s| {
            s.witnesses.begun.insert(goal.is, Filled::default());
            s.witnesses.whole.insert(goal.is);
            s.sought_whole(goal)
        })
    }

    fn sought_whole(&mut self, goal: Goal) -> Try<P> {
        let n = self.type_term(goal.is);
        self.see(n);
        self.close(goal)
    }

    /// The first field that a later one names is a statement.
    fn begins_with_a_proof(&mut self, it: St) -> Try<bool> {
        let (holes, fields) = (self.holes(it), self.at_holes(it));
        let first = holes.iter().position(|&x| x != Val::NONE);
        first.map_or(Ok(false), |k| self.is_a_statement(fields[k]))
    }

    /// A declared record with a field of a call among its arguments.
    fn names_a_call(&mut self, it: St) -> bool {
        let head = self.former(it);
        matches!(self.view(head), View::Record(..)) && {
            let n = self.type_term(it);
            let of_a_call = |&x: &N| {
                matches!(self.head(x), Head::Proj(_)) && self.head(self.kid(x, 0)) == Head::App
            };
            self.kids(n).iter().any(of_a_call)
        }
    }

    /// What the form of the goal allows at this moment: values for a record's fields, the parts of an equation, a split for a sum,
    /// what a stuck type has computed to.
    pub fn try_values(&mut self, goal: Goal, at: Moment) -> Try<Option<P>> {
        let it = goal.is;
        if self.says(it) != Says::Record {
            return match at {
                Moment::BeforeLemmas => self.by_the_other_constant(goal),
                Moment::BeforeSplits => self.by_two_orders(goal),
                Moment::AtADeadEnd if self.says(it) == Says::Sum => {
                    let open = self.a_side_turns_on(goal)?;
                    open.map(|it| self.split(it, goal)).transpose()
                }
                Moment::AtADeadEnd if self.witnesses.stays.0 => Ok(None),
                Moment::AtADeadEnd if self.says(it) == Says::Opaque => self.as_computed(it),
                Moment::AtADeadEnd if *self.way.kept_whole.get() == Some(it) => Ok(None),
                Moment::AtADeadEnd => self.by_the_parts_of_an_equation(goal),
                _ => Ok(None),
            };
        }
        let whole = self.witnesses.whole.contains(&it);
        let known = self.how_much_is_known();
        let (share, depth) = match at {
            _ if self.ground && at != Moment::AtADeadEnd && !whole => return Ok(None),
            Moment::BeforeLemmas if whole => return self.a_pair_from_a_lemma(it, true),
            Moment::BeforeLemmas => (SHARES[0], self.facts.large_opened.0),
            Moment::BeforeSplits => (SHARES[1], 0),
            Moment::AtADeadEnd => (u64::MAX, known),
            _ => (SHARES[1], known),
        };
        // (the try of a premise keeps steps for its later moments)
        let left = self.until.saturating_sub(self.steps());
        let share = match self.premises.trying.is_empty() {
            true => share,
            false => share.min((left / 4).max(LEAST)),
        };
        if !self.witnesses.tried.insert((it, at, depth, self.epoch())) {
            return Ok(None);
        }
        let since = self.breaks();
        if let found @ Some(_) = self.a_pair_from_a_lemma(it, at > Moment::BeforeLemmas)? {
            return Ok(found);
        } else if !self.may_choose_on(since) {
            return Ok(None);
        }
        let Some(begun) = self.witnesses.begun.get(&it).cloned() else {
            return Ok(None);
        };
        if at > Moment::AtADeadEnd && self.see_what_is_fixed(it, &begun) {
            return self.close(goal).map(Some);
        }
        match self.a_try(share, |s| s.fill(it, begun, Some(at))) {
            Ok(done) => Ok(done.ok()),
            Err(Stop::Count(count)) if share == u64::MAX => Err(Stop::Count(count)),
            Err(_) => Ok(None),
        }
    }

    /// Brings into sight the calls in later fields that name no field to come; at a choice, those alone of an equation that
    /// forces the value. Whether one is new.
    fn see_what_is_fixed(&mut self, it: St, done: &Filled) -> bool {
        let (next, before) = (self.holes(it)[done.values.len()], self.equal.seen.len());
        let mut todo = Vec::new();
        let chooses = self.chooses();
        for (it, firm) in self.later(it, &done.values, next) {
            match self.says(it) {
                Says::Eq(a, b) if chooses => {
                    let (p, t) = if self.node(a).holes { (a, b) } else { (b, a) };
                    let solves = |s: &mut Self| {
                        let x = s.read(next, Val::NONE);
                        s.linear_in(x, p).is_some_and(|it| it.0.is_pos())
                    };
                    let forces = matches!(self.head(p), Head::Con(_)) || solves(self);
                    todo.extend(
                        [p, t]
                            .into_iter()
                            .filter(|_| firm && forces && !self.node(t).holes),
                    );
                }
                _ if chooses => {}
                Says::Le(a, b) | Says::Eq(a, b) => todo.extend([a, b]),
                Says::Opaque => todo.push(self.type_term(it)),
                _ => {}
            }
        }
        let mut met = Set::default();
        while let Some(n) = todo.pop() {
            self.toil(1);
            match (self.node(n).holes, self.head(n)) {
                _ if !met.insert(n) => {}
                (true, Head::App) => todo.extend(self.spine(n).1),
                (true, Head::Op(_) | Head::Suc | Head::Con(_)) => todo.extend(self.fields(n)),
                (false, Head::App | Head::Elim(_)) => self.see(n),
                _ => {}
            }
        }
        self.equal.seen.len() > before
    }

    /// A number that grows with the facts, the equations and the means.
    fn how_much_is_known(&self) -> u64 {
        ((self.facts.all.len() + self.equal.joined.len()) as u64) << 8 | self.epoch()
    }

    /// The goal is a record for whose fields no value was found.
    pub fn lacks_a_value(&self, goal: Goal) -> bool {
        self.witnesses.begun.get(&goal.is).is_some()
    }

    /// Fills the fields after those that are done. With no moment nothing is guessed, and `Err` has the fields before the first that
    /// needs a guess.
    fn fill(&mut self, it: St, mut done: Filled, at: Option<Moment>) -> Try<Result<P, Filled>> {
        self.descend();
        let (head, holes) = (self.former(it), self.holes(it));
        while let Some(&hole) = holes.get(done.values.len()) {
            self.has_steps()?;
            let k = done.values.len();
            let ty = (self.tc.m).entry_type(head, FIELDS, k, |_, j| done.values[j]);
            let field = self.stated(ty);
            let later = self.later(it, &done.values, hole);
            let hole = hole.some().map(|x| self.read(x, Val::NONE));
            let kind = self.kind_of_field(field, hole, &later)?;
            let told = match kind {
                Field::Proved => hole.and_then(|_| self.carried_by_a_pair(field)),
                _ => hole.and_then(|x| self.told(x, &later)),
            };
            let value = match (kind, told, at) {
                (Field::Proved, None, _) => {
                    if hole.is_none() && self.turns_on_an_order((it, &done), field, at)? {
                        return Err(Stop::Open(None));
                    }
                    let p = self.prove_unless_it_failed(field)?;
                    done.proofs.push(p);
                    (done.values).push(hole.map_or(Val::STAR, |_| self.as_value(p, ty)));
                    continue;
                }
                (_, Some(t), _) if self.is_of_type(t, ty) => self.shown(t),
                (_, _, None) => return Ok(Err(done)),
                (kind, _, Some(at)) => {
                    let element = matches!(kind, Field::Element);
                    return (self.guess((it, done), (field, hole, element), &later, at)).map(Ok);
                }
            };
            done.proofs.push(self.val(value, ty));
            done.values.push(value);
        }
        let (ty, labels) = (self.ty(it), self.tc.m.labels(head));
        Ok(Ok(
            self.pf(Pf::Rec(labels, done.proofs.into()), Of::Type(ty))
        ))
    }

    /// For `grind_qf`, at an order that the arithmetic alone does not give, the later fields are tried first. If they stay open, the
    /// candidate fails. If they are proved and the order holds at the values, it is noted, to be made a case. Whether to give the candidate up.
    fn turns_on_an_order(
        &mut self,
        (it, done): (St, &Filled),
        field: St,
        at: Option<Moment>,
    ) -> Try<bool> {
        let Says::Le(a, b) = self.says(field) else {
            return Ok(false);
        };
        if !self.ground || at.is_none() || self.follows_le(a, b)?.is_some() {
            return Ok(false);
        }
        let mut more = done.clone();
        more.values.push(Val::STAR);
        more.proofs.push(self.refl(a));
        let rest = self.a_try(SHARES[2], |s| s.fill(it, more, at));
        let lacks = matches!(rest, Ok(Ok(_))) && self.value(a) <= self.value(b);
        if lacks && !self.of_premises.lacked.contains(&(a, b)) {
            self.of_premises.lacked.push((a, b));
        }
        // (the value would not compute under that case, so an order with a short proof, or beside a value that others read, is proved here)
        let short = |s: &mut Self| s.under(|s, _| s.prove(field));
        let waits = lacks && !self.how.means.holds_back && self.a_try(SHARES[2], short).is_err();
        Ok(waits || !matches!(rest, Ok(Ok(_)) | Err(Stop::Count(_))))
    }

    /// A field that stayed open beside one candidate, and does not name it, stays open beside the next.
    fn prove_unless_it_failed(&mut self, field: St) -> Try<P> {
        let known = self.how_much_is_known() << 8 | self.way.stage.0;
        let key = (
            self.first_to_say(field),
            Vec::new(),
            self.cx.env.list,
            known,
        );
        if self.tries > 0 && self.of_witnesses.failed.contains(&key) {
            return Err(Stop::Open(None));
        }
        let since = self.breaks();
        let done = self.under(|s, _| s.prove(field));
        let cut = self.breaks() > since && self.a_cut_bars();
        if matches!(done, Err(Stop::Open(None))) && !(self.witnesses.brief.0 || cut) {
            self.of_witnesses.failed.insert(key);
        }
        done
    }

    fn holes(&mut self, it: St) -> Rc<[Val]> {
        kept!(self.of_witnesses.holes, it, {
            let head = self.former(it);
            let named = self.tc.m.named_later(self.tc.m.tele(head, FIELDS));
            let mut all = Vec::new();
            for (k, named) in named.into_iter().enumerate() {
                all.push(match named {
                    true => {
                        let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| all[j]);
                        self.tc.rigid(ty).1
                    }
                    false => Val::NONE,
                });
            }
            Rc::<[Val]>::from(all)
        })
    }

    /// What the fields that name the next one state, through records and sums, with `next` in its place.
    fn later(&mut self, it: St, values: &[Val], next: Val) -> Vec<Later> {
        let (head, holes, k) = (self.former(it), self.holes(it), values.len());
        let (tele, mut todo) = (self.tc.m.tele(head, FIELDS), Vec::new());
        for j in (k + 1..tele.len()).rev().filter(|_| holes[k] != Val::NONE) {
            self.toil(1);
            let x = (j - 1 - k) as u32;
            if self.tc.m.terms.mentions(tele[j], x, x + 1) {
                let to_come = |i| if i == k { next } else { holes[i] };
                let earlier = |_: &mut _, i| values.get(i).map_or_else(|| to_come(i), |&v| v);
                let ty = self.tc.m.entry_type(head, FIELDS, j, earlier);
                todo.push((self.stated(ty), true, 0));
            }
        }
        let (mut found, far) = (Vec::new(), self.reads_at_length());
        while let Some((it, outer, deep)) = todo.pop() {
            self.toil(1);
            let (mut inner, firm) = match self.says(it) {
                Says::Each => (self.parts(it).to_vec(), outer),
                Says::Record => (self.at_holes(it), outer),
                Says::Sum => (self.inner(it), false),
                _ => (Vec::new(), outer),
            };
            found.push((it, outer));
            inner.dedup();
            let goes_on = deep < DEEP || far && deep < 8 * DEEP && found.len() < 2_000;
            let inner = inner.into_iter().rev().filter(|_| goes_on);
            todo.extend(inner.map(|it| (it, firm, deep + 1)));
        }
        found
    }

    /// The types of the fields, at holes for those that they name.
    pub fn at_holes(&mut self, it: St) -> Vec<St> {
        let (head, holes) = (self.former(it), self.holes(it));
        let each = |k| {
            let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| holes[j]);
            self.stated(ty)
        };
        (0..holes.len()).map(each).collect()
    }

    fn kind_of_field(&mut self, field: St, hole: Option<N>, later: &[Later]) -> Try<Field> {
        let ty = self.ty(field);
        if !(self.is_a_statement(field)? || self.holds_nothing(ty, 1)) {
            return Ok(Field::Value);
        }
        let chosen = self.says(field) == Says::Opaque
            && hole.is_some_and(|x| {
                later.iter().any(|&(it, _)| {
                    let by_parts = matches!(self.says(it), Says::Each | Says::Record | Says::Sum);
                    (!by_parts || self.predicate(it).is_some()) && {
                        let n = self.type_term(it);
                        self.names(n, x)
                    }
                })
            });
        Ok(if chosen {
            Field::Element
        } else {
            Field::Proved
        })
    }

    /// Whether the hole stands in the term, or may.
    fn names(&mut self, n: N, hole: N) -> bool {
        let (mut todo, mut seen) = (vec![n], Set::default());
        while let Some(n) = todo.pop() {
            self.toil(1);
            if n == hole
                || matches!(self.head(n), Head::Unknown(_) | Head::Unread(_)) && self.node(n).holes
            {
                return true;
            }
            todo.extend(
                (self.kids(n).iter()).filter(|&&it| self.node(it).holes && seen.insert(it)),
            );
        }
        false
    }

    /// The other side of the first equation that has the hole for a side, if it names no field to come.
    fn told(&mut self, hole: N, later: &[Later]) -> Option<N> {
        (later.iter().filter(|it| it.1)).find_map(|&(it, _)| match self.says(it) {
            Says::Eq(x, t) | Says::Eq(t, x) if x == hole && !self.node(t).holes => Some(t),
            _ => None,
        })
    }

    /// For a field that holds data on which no later statement depends: an element that a dependent record at hand holds.
    fn carried_by_a_pair(&mut self, field: St) -> Option<N> {
        let ty = self.ty(field);
        let data =
            self.says(field) == Says::Opaque && !plain::no_value(self.tc, &self.kit, self.cx, ty);
        data.then(|| self.in_pairs(ty, true).first().copied())?
    }

    pub fn is_of_type(&mut self, n: N, ty: Val) -> bool {
        let its = self.type_of(n);
        self.one_type(its, ty)
    }

    /// Tries each candidate in turn, until the later fields are proved.
    fn guess(
        &mut self,
        (it, done): (St, Filled),
        (field, hole, element): (St, Option<N>, bool),
        later: &[Later],
        at: Moment,
    ) -> Try<P> {
        let ty = self.ty(field);
        let mut all = self.candidates((it, field), hole, later, at)?;
        let a_number = self.of_numbers_type(field);
        if let (Some(x), Moment::Solved) = (hole.filter(|_| a_number), at) {
            let above = self.suc(x);
            let later = self.later(it, &done.values, self.node(above).val);
            let below = self.where_calls_fit((x, ty), &later)?;
            all.extend(below.into_iter().map(|n| (self.suc(n), false)));
        }
        let (place, mut past) = ((it, done.values.clone()), false);
        let owed = self.of_witnesses.owed.get(&place).copied();
        all.sort_by_key(|it| Some(it.0) != owed);
        let with = |mut done: Filled, value, proof| {
            done.values.push(value);
            done.proofs.push(proof);
            done
        };
        // (all are tried with the first means; with those of a later stage only once that has nothing else to add)
        let (now, known) = (self.way.stage.0, self.how_much_is_known());
        let last = (self.holes(it)[done.values.len() + 1..].iter()).all(|&x| x == Val::NONE);
        let late = now > 0 && at > Moment::AtADeadEnd;
        let stages = [0, now].into_iter().take(1 + usize::from(late));
        for (stage, (n, brief)) in stages.flat_map(|s| all.iter().map(move |&it| (s, it))) {
            let value = self.shown(n);
            let more = with(done.clone(), value, self.val(value, ty));
            let key = (
                it,
                more.values.clone(),
                self.cx.env.list,
                known << 8 | stage << 1 | u64::from(brief),
            );
            if self.of_witnesses.failed.contains(&key) {
                continue;
