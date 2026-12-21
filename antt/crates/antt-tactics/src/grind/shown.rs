// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a refusal shows of the case that was left open.

use super::Search;
use super::check::Checked;
use super::facts::From;
use super::keys::Source;
use super::proof::Pf;
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::terms::{Code, Head, N};
use super::trail::kept;
use crate::no::Part;
use crate::omega::kit::{K, Numerals};
use antt_values::cube::FIELDS;
use antt_values::{Cx, DefId, Entry, Name, Node, Scope, Set, Tag, Val, View};

/// A term above `LONG` nodes is left out, one up to `SHORT` counts as short, and so many bytes of a term are shown.
const LONG: u32 = 300;
const SHORT: u32 = 24;
const BYTES: u32 = 400;
/// A call that stands for a match is shown up to so many nodes.
const CALL: u32 = 60;
/// How many values are handed over, and how many terms that were not looked into.
const ROWS: usize = 24;
pub const FEW: usize = 3;
/// The rank after those of the goal's outermost terms.
const INNER: u32 = LONG + 1;

fn clipped(it: Part) -> Part {
    Part::Clipped(it.into(), BYTES)
}

/// A term that cannot be shown is left out of a list.
fn clipped_if_shown(it: Part) -> Option<Part> {
    (!matches!(it, Part::Word(_))).then(|| clipped(it))
}

fn pair(term: Part, value: Part, (rank, kept): (u32, bool)) -> Part {
    let rank = Part::Number(rank.into());
    Part::Row(vec![
        ("term", term),
        ("value", value),
        ("rank", rank),
        ("kept", Part::Flag(kept)),
    ])
}

/// A term with the place that its value has among the others.
struct Row {
    term: N,
    rank: u32,
    short: bool,
}

impl Search<'_, '_, '_> {
    /// The value in as much of the context as it needs, under the names of the binders.
    pub fn as_shown(&mut self, v: Val) -> Part {
        let (from, x) = (self.tc.cx.depth, self.tc.m.name("x"));
        let to = self.tc.m.reach(v, &mut Default::default());
        let to = to.clamp(self.call.cx.depth, self.cx.depth);
        let name = |l| {
            let own = || self.tc.names.get(l as usize).copied();
            let name = (self.var_of_level(l).map(|it| self.proofs.var(it).name)).or_else(own);
            name.filter(|&it| it != Name(0)).unwrap_or(x)
        };
        let names = Vec::from_iter((from..to).map(name));
        let cx = self.tc.m.outer(self.cx, to);
        // (the types of all these binders are shown with it)
        let t = self
            .can_be_shown(cx, v)
            .then(|| self.tc.reading(cx, v))
            .flatten();
        t.map_or(Part::Word("…"), |t| Part::TmUnder(cx, t, names.into()))
    }

    /// The context in which the text has made its call, which a tactic that asks under binders has extended.
    fn home(&self) -> Cx {
        let depth = self.call.cx.depth.min(self.tc.names.len() as u32);
        self.tc.m.outer(self.call.cx, depth)
    }

    /// The value has a term, and so has the type of each binder past those of the text, under the binders before it.
    pub fn can_be_shown(&mut self, cx: Cx, v: Val) -> bool {
        self.tc.reading(cx, v).is_some()
            && (self.home().depth..cx.depth).all(|l| {
                let (outer, ty) = (self.tc.m.outer(cx, l), self.tc.m.type_at(cx, l));
                ty != Val::NONE && self.tc.reading(outer, ty).is_some()
            })
    }

    fn var_of_level(&self, l: u32) -> Option<super::proof::V> {
        let v = self.tc.m.at_level(self.cx.env, l);
        let binder = (v.tag() == Tag::Var).then(|| self.tc.m.binder_of(v))?;
        self.proofs.var_at.get(&(l, binder)).copied()
    }

    /// A match that waits is shown as the call that the text wrote, if that is short; any other term as it has computed.
    fn spelled(&mut self, n: N) -> Val {
        self.descend();
        kept!(self.spellings, n, {
            let (mut head, shown) = (n, self.shown(n));
            while matches!(self.head(head), Head::App | Head::Proj(_)) {
                head = self.kid(head, 0);
            }
            match self.head(head) {
                Head::Elim(_) if self.size_shown(shown, CALL).0 <= CALL => shown,
                Head::Code(..) => shown,
                _ if self.kids(n).is_empty() => self.node(n).val,
                _ => {
                    let parts = self.kids(n).to_vec().into_iter();
                    let parts = Vec::from_iter(parts.map(|it| self.spelled(it)));
                    self.rebuilt(n, &parts)
                }
            }
        })
    }

    fn shown_term(&mut self, n: N) -> Part {
        let v = self.spelled(n);
        self.as_shown(v)
    }

    /// No chain of instances leads to it, and it names nothing that a case has bound.
    fn may_be_written(&mut self, n: N) -> bool {
        let named = self.bound_in(self.node(n).val);
        self.node(n).chain == 0 && named.iter().all(|x| self.way.bound.contains(x))
    }

    /// How many nodes it has as it is written, counted up to just past `most`, and whether it holds a function.
    fn size_shown(&mut self, v: Val, most: u32) -> (u32, bool) {
        let (m, mut todo, mut size, mut code) = (&mut *self.tc.m, vec![v], 0, false);
        while let Some(v) = todo.pop().filter(|_| size <= most) {
            let v = match v.tag() == Tag::Cell && !m.is_put_off(v) {
                true => m.open(v),
                false => v,
            };
            size += 1;
            code |= v.tag() == Tag::Lam;
            if v.tag() > Tag::Lit && v.tag() != Tag::Var {
                if m.is_closure(v) {
                    size += u32::from(m.terms.weight(m.text_in(v)));
                }
                todo.extend(m.parts(v).from(m.has_lenv(v).into()).iter());
            }
        }
        self.toil(u64::from(size.min(most)) / 8);
        (size, code)
    }

    /// The sides of an order or an equation, or the type itself.
    pub fn terms_of(&mut self, it: St) -> Vec<N> {
        match self.says(it) {
            Says::Le(a, b) | Says::Eq(a, b) => vec![b, a],
            _ => vec![self.type_term(it)],
        }
    }

    /// It is stuck, so that a value says something of it.
    fn may_have_a_row(&self, n: N) -> bool {
        use Head::*;
        matches!(
            self.head(n),
            Var(..) | Const(..) | App | Op(_) | Proj(_) | Elim(_) | Unknown(_)
        ) && self.summands(n).is_none()
    }

    /// The terms of the text that are in sight, in the order in which their values are told.
    fn rows(&mut self, goal: Goal) -> Vec<Row> {
        let tops = self.terms_of(goal.part);
        let (mut outer, mut todo, mut met) = (Vec::new(), tops.clone(), Set::default());
        while let Some(n) = todo.pop() {
            if met.insert(n) {
                if matches!(self.head(n), Head::Op(_) | Head::Suc) {
                    todo.extend(self.kids(n));
                }
                outer.extend(self.may_have_a_row(n).then_some(n));
            }
            self.toil(1);
        }
        let inner = Vec::from_iter(
            outer
                .iter()
                .filter(|&&n| !matches!(self.head(n), Head::Op(_)))
                .flat_map(|&n| self.kids(n).to_vec()),
        );
        let inner = Set::from_iter(self.all_within(&inner));
        let of_the_goal = Set::from_iter(self.all_within(&tops));
        let mut rows = Vec::new();
        for term in self.equal.seen.so_far() {
            if !(self.may_have_a_row(term) && self.may_be_written(term)) {
                continue;
            }
            let spelled = self.spelled(term);
            let (size, code) = self.size_shown(spelled, LONG);
            let short = size <= SHORT && !code;
            let rank = match (of_the_goal.contains(&term), short) {
                _ if met.contains(&term) && !inner.contains(&term) => LONG.saturating_sub(size),
                (true, true) => INNER,
                (false, true) => INNER + 1,
                _ => INNER + 2,
            };
            rows.extend((size <= LONG).then_some(Row { term, rank, short }));
        }
        let level = |n| match self.head(n) {
            Head::Var(l, _) => l,
            _ => u32::MAX,
        };
        rows.sort_by_key(|it| (it.rank, level(it.term), it.term));
        rows
    }

    /// The value that the case tells of the term.
    fn told_of(&mut self, n: N) -> Option<Val> {
        if self.is_a_number(n) {
            let value = self.told_value(n)?;
            return Some(self.tc.numeral_value(&value));
        }
        let form = self
            .form(n)
            .filter(|&it| matches!(self.head(it), Head::Con(_) | Head::Lit(_)))?;
        let (shown, ty) = (self.spelled(form), self.type_of(n));
        Some(self.tc.m.typed(shown, ty))
    }

    /// The values, and how many more terms have one.
    pub fn values_shown(&mut self, goal: Goal, checked: Option<&Checked>) -> (Vec<Part>, usize) {
        let (mut all, mut more, mut had) = (Vec::new(), 0, Set::default());
        for Row { term, rank, short } in self.rows(goal) {
            let Some(told) = self.told_of(term) else {
                continue;
            };
            had.insert(term);
            if all.len() == ROWS {
                more += 1;
                continue;
            }
            let value = match checked {
                None => Some(self.as_shown(told)),
                Some(it) => self.at_the_values(it, self.shown(term)),
            };
            let kept = rank < INNER || short && (checked.is_some() || told.tag() == Tag::Nat);
            match value {
                Some(value) => all.push(pair(self.shown_term(term), value, (rank, kept))),
                None => more += 1,
            }
        }
        if let Some(it) = checked {
            let tops = self.terms_of(goal.part);
            let mut front = Vec::new();
            for n in self.all_within(&tops) {
                let named = matches!(self.head(n), Head::Var(..) | Head::Proj(_));
                let ty = if named && !had.contains(&n) {
                    self.type_head(n)
                } else {
                    continue;
                };
                let says = self.stated(ty);
                if self.says(says) == Says::Data
                    && ty.tag() == Tag::Data
                    && let Some(value) = self.at_the_values(it, self.shown(n))
                {
                    front.push((n, pair(self.shown_term(n), value, (INNER, true))));
                }
            }
            front.sort_by_key(|it| it.0);
            all.splice(0..0, front.into_iter().map(|it| it.1));
        }
        (all, more)
    }

    /// What the term computes to at these values, if that is closed.
    fn at_the_values(&mut self, it: &Checked, v: Val) -> Option<Part> {
        let (cx, ty) = (self.cx, self.tc.own_type(v)?);
        let t = quoted(self.tc.m, cx, v, Val::NONE)?;
        let ty = quoted(self.tc.m, cx, ty, Val::NONE)?;
        let mut values = it.values.clone();
        values.resize(cx.depth as usize, Val::NONE);
        let given = |x: &u32| values[(cx.depth - 1 - x) as usize] != Val::NONE;
        let terms = self.tc.m.terms;
        ([t, ty].iter())
            .all(|&t| terms.all_free(t).iter().all(given))
            .then_some(())?;
        let at = (self.tc.m).push_all(Scope::empty(cx.env.lv), values.iter().copied());
        let [v, ty] = [t, ty].map(|t| self.tc.m.eval_in(at, t));
        let t = self.tc.normal_within(20_000, cx, (v, ty), true)?;
        (self.tc.m.terms.loose(t) == 0).then_some(Part::Tm(self.home(), t))
    }

    /// The part of the goal; if it is long, with the sides computed.
    pub fn part_shown(&mut self, goal: Goal) -> Part {
        let ty = self.ty(goal.part);
        let mut ty = self.tc.m.open(ty);
        if let (Says::Le(a, _) | Says::Eq(a, _), View::Call(d, lv, args)) =
            (self.says(goal.part), self.view(ty))
            && self.size_shown(ty, CALL).0 > CALL
        {
            let (mut args, of) = (args.to_vec(), self.type_of(a));
            for side in args.iter_mut().rev().take(2) {
                if self.lies_in(*side, of) {
