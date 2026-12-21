// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an editor is told: types at nodes, names and binders, fields at labels, and what was filled in.
//! A run takes notes, and looks no further than at a goal's head as it stands. The notes are worked out when the group
//! ends, beside its meter, so that no verdict hangs on the editor.

use crate::call::{Const, Head, Leading, Prefix, binder};
use crate::fit::{At, Call, Slot};
use crate::{Cx, El, Sort};
use antt_tree::Place;
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{Filled, Hover, Hovered, Shows};
use antt_tree::syntax::{ArgKind, Marks, Tm as Text, TmId, Var};
use antt_values::data::spine;
use antt_values::hash::Map;
use antt_values::{BitSet, BlankId, Lenv, Levels, Name, Node, RecId, Scope, Tm, Val, View};

pub enum Noted {
    Plain(Hovered, Shows),
    Typed(Hovered, fn(Shown) -> Shows, Val),
    Term(TmId, Tm, Val),
    Bound(Var),
    /// a label, with the type of its value
    Label(Place, Val),
    Head(TmId, Prefix),
    /// a name that a tactic has read as this term, whose last so many arguments the text leaves out
    ReadAs(TmId, Tm, usize),
    Round(Box<Round>),
    /// the head of that number is applied to something that is no function
    Broken(u32),
    /// the application that it heads is refused: the level arguments so far, and which of them are not known
    Refused(Box<Round>, Levels, BitSet),
    /// the application that it heads is whole
    Used(u32),
    Written(Place, Tm),
    /// an argument in a declaration's own types
    LeftOut(Place, BlankOrigin, Tm),
    Goal(TmId, Val),
}

impl Noted {
    /// The head whose round it is, and its terms.
    fn terms(&mut self) -> (u32, &mut [Tm]) {
        match self {
            Noted::Round(it) => (it.head, &mut it.terms),
            Noted::Term(_, t, _)
            | Noted::ReadAs(_, t, _)
            | Noted::Written(_, t)
            | Noted::LeftOut(_, _, t) => (NONE, std::slice::from_mut(t)),
            _ => (NONE, &mut []),
        }
    }
}

/// A constant or term at as many arguments as its type shows places.
pub struct Round {
    head: u32,
    of: TmId,
    thing: Thing,
    con: bool,
    /// how many places lead, and the skeleton after them
    silent: usize,
    skeleton: u32,
    scope: Scope,
    slots: Vec<Slot>,
    terms: Vec<Tm>,
    values: Vec<Val>,
    cod: Tm,
}

/// no head is noted
pub const NONE: u32 = u32::MAX;

fn covers(outer: Place, inner: Place) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

impl El<'_, '_> {
    #[cold]
    fn noted(&mut self, cx: Cx, it: Noted) -> u32 {
        if self.ambient(cx).again != 0 {
            return NONE;
        }
        self.told.hovers.push((cx, it));
        self.told.hovers.len() as u32 - 1
    }

    /// Work for a reader, whose steps are not the run's. Nothing, if it meets a limit.
    pub fn uncounted<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let work = |el: &mut Self| {
            el.looks.passes(antt_tree::looks::Door::ForAReader);
            work(el)
        };
        let form = self.lifts.for_a_form;
        let done = antt_values::view::for_a_reader(self, |el| el.m, work);
        self.lifts.for_a_form = form;
        done.map_err(|it| self.looks.felt(crate::limit_of(it))).ok()
    }

    #[inline]
    pub fn hover(&mut self, cx: Cx, it: impl FnOnce() -> Noted) {
        if self.mode.hovers {
            self.noted(cx, it());
        }
    }

    /// `how`: `Shows::Checked` or `Shows::Synthesized`.
    #[inline]
    pub fn hover_node(&mut self, cx: Cx, e: TmId, how: fn(Shown) -> Shows, tm: Tm, ty: Val) {
        if self.mode.hovers {
            self.noted(cx, Noted::Typed(Hovered::Node(e), how, ty));
            self.noted(cx, Noted::Term(e, tm, ty));
        }
    }

    /// A λ that the text does not write stands around `e`, which has its type beneath.
    pub fn inserts_before(&self, e: TmId, goal: crate::Goal) -> bool {
        let binds = matches!(
            self.tree[e],
            Text::Lam(..) | Text::Elim { subject: None, .. } | Text::Unfold(..)
        );
        !binds && self.place(goal.ahead).0.is_some()
    }

    #[cold]
    pub fn note_the_goal(&mut self, cx: Cx, e: TmId, ty: Val) {
        let head = self.m.open(ty);
        let (table, id, sort) = match self.m.view(head) {
            View::Call(d, ..) | View::Rigid(d, ..) => (Table::Def, d.0, 0),
            View::Data(d, sort, ..) => (Table::Data, d.0, sort),
            View::Record(r, ..) => (Table::Record, r.0, 0),
            _ => return,
        };
        if (self.looks).parts_are_wanted(Ref(table, self.m.outer_id(id).1), sort) {
            self.noted(cx, Noted::Goal(e, ty));
        }
    }

    pub fn hover_name(&mut self, cx: Cx, at: Hovered, ty: Val) {
        self.hover(cx, || Noted::Typed(at, Shows::Name, ty));
    }

    #[inline]
    pub fn hover_type(&mut self, cx: Cx, e: TmId, tm: Tm, sort: Sort) {
        if !self.mode.hovers {
            return;
        }
        let sortless = match sort {
            Sort::Kan(l) => {
                return self.hover_node(cx, e, Shows::Checked, tm, self.m.universe_at(l));
            }
            Sort::Pre => Sortless::Pretype,
            Sort::Interval => Sortless::Interval,
            Sort::Cof => Sortless::Cofibrations,
            Sort::Proof => Sortless::Proofs,
        };
        if sort == Sort::Pre {
            self.noted(cx, Noted::Term(e, tm, Val::NONE));
        }
        let it = Noted::Plain(Hovered::Node(e), Shows::Sortless(sortless));
        self.noted(cx, it);
    }

    pub fn hover_field(&mut self, cx: Cx, at: Hovered, r: Option<RecId>, k: usize, given: bool) {
        if let (true, Some(r)) = (self.mode.hovers, r) {
            let (record, k) = (self.m.outer_id(r.0).1, k as u32);
            self.noted(cx, Noted::Plain(at, Shows::Field { record, k, given }));
        }
    }

    /// Of the fields noted since `from`, on the way to one, that one counts; `of`: the projection.
    pub fn the_last_field_counts(&mut self, from: usize, of: Option<TmId>) {
        let all = &mut self.told.hovers;
        if all.len() > from {
            all.drain(from..all.len() - 1);
            if let (Some(e), Some((_, Noted::Plain(at, _)))) = (of, all.last_mut()) {
                *at = Hovered::LabelOf(e);
            }
        }
    }

    /// What was noted since `from` is told if the run ends here, as far as nothing in it is given up.
    pub fn keep_hovers_aside(&mut self, from: usize) {
        let mut these = self.told.hovers.split_off(from);
        if !self.nothing_open() {
            these.retain(|it| match it.1 {
                Noted::Typed(_, _, ty) => self.uncounted(|el| el.first_open(ty)) == Some(None),
                _ => matches!(it.1, Noted::Plain(..) | Noted::Bound(_)),
            });
        }
        let (at, before) = &self.told.refused_hovers;
        if *at != from || before.len() <= these.len() {
            self.told.refused_hovers = (from, these);
        }
    }

    /// Adds the notes kept from a dropped try, with withdrawn definitions written out. A note that names one with no body tells nothing more.
    pub(crate) fn takes_the_hovers_kept_aside(&mut self) {
        let mut all = std::mem::take(&mut self.told.refused_hovers.1);
        if all.is_empty() {
            return;
        }
        // (each body names earlier ones alone, and a term comes after its parts: so a part is gone through once)
        let gone = self.items.withdrawn.sorted();
        let mut todo = Vec::from_iter(gone.iter().filter_map(|it| it.1.1).flatten());
        let (bodies, some) = (todo.len(), !gone.is_empty());
        let terms = all.iter_mut().flat_map(|it| &*it.1.terms().1);
        todo.extend(terms.filter(|t| some && **t != Tm(0)));
        todo[bodies..].sort_unstable_by_key(|t| t.0);
        let mut done: Map<Tm, Option<Tm>> = Map::default();
        for t in todo {
            let written = self.unless_it_stops(|el| {
                let (mut met, mut lost) = (false, false);
                let new = el.m.rewrite(t, &mut |m, part, _| {
                    let its = done.get(&part).copied().or_else(|| {
                        let both = el.items.withdrawn.get(&m.terms.def(part)?.0)?.1;
                        let both = both.map(|it| it.map(|t| done.get(&t).copied().flatten()));
                        Some(match both {
                            Some([Some(ty), Some(body)]) => Some(m.out().mk(Node::The(ty, body))),
                            _ => None,
                        })
                    })?;
                    (met, lost) = (met || its != Some(part), lost || its.is_none());
                    its.or(Some(part))
                });
                (!lost).then_some(if met { new } else { t })
            });
            done.insert(t, written.flatten());
        }
        for (cx, mut it) in all {
            let (head, terms) = it.terms();
            let put = |t: &mut Tm| done.get(t).map_or(Some(*t), |it| *it).map(|it| *t = it);
            let stands = terms.iter_mut().try_for_each(put);
            let it = stands.map_or(Noted::Broken(head), |()| it);
            self.told.hovers.push((cx, it));
        }
    }

    /// The head of the application that is applied next.
    #[inline]
    pub fn hover_head(&mut self, cx: Cx, e: TmId, prefix: Prefix) {
        if self.mode.hovers {
            self.told.head = Some(self.noted(cx, Noted::Head(e, prefix)));
        }
    }

    /// The text beneath is one more reading of a clause.
    pub fn in_a_copy(&mut self, cx: Cx) -> Cx {
        if !self.mode.hovers {
            return cx;
        }
        self.told.copies += 1;
        let copy = self.told.copies;
        self.with_ambient(cx, |it| it.copy = copy)
    }

    #[cold]
    pub fn hover_round(
        &mut self,
        (cx, of, head): (Cx, TmId, u32),
        (c, slots, terms): (&Call, Vec<Slot>, Vec<Tm>),
        (leading, skeleton): (Option<Leading>, u32),
    ) {
        let silent = self.how_many(leading);
        let it = Round {
            head,
            of,
            thing: c.head,
            con: c.con.is_some(),
            silent,
            skeleton,
            scope: c.scope,
            slots,
            terms,
            values: self.calls.values[c.base..][..c.len].to_vec(),
            cod: c.cod,
        };
        self.noted(cx, Noted::Round(Box::new(it)));
    }

    /// A constructor `of` a chain, as a round of its own. `all`: the values of its parameters, then anything for its fields.
    #[cold]
    pub fn hover_link(
        &mut self,
        (cx, of): (Cx, TmId),
        (thing, skeleton, mut cod): (Thing, u32, Tm),
        (scope, all): (Scope, Val),
        fields: &[Tm],
    ) {
        let (args, mut values) = (self.head_and_args(of).1, self.m.parts(all).to_vec());
        values.push(Val::STAR);
        let (silent, mut slots) = (values.len() - fields.len(), Vec::new());
        while let Node::Pi(dom, rest) = self.m.node(cod) {
            let arg = (slots.len().checked_sub(silent)).map(|k| self.tree[args][k]);
            let (is, at) = match arg.map(|it| (it.kind, it.upto)) {
                Some((ArgKind::Explicit(e), upto)) => (At::Text(e), upto),
                _ => (At::Found, self.tree.at(of)),
            };
            let (by_name, applied, was) = (false, false, None);
            slots.push(Slot {
                dom,
                is,
                at,
                by_name,
                applied,
                was,
                lacks: None,
            });
            cod = rest;
        }
        let it = Round {
            head: NONE,
            of,
            thing,
            con: true,
            silent,
            skeleton,
            scope,
            slots,
            terms: [&vec![Tm(0); silent], fields].concat(),
            values,
            cod,
        };
        self.noted(cx, Noted::Round(Box::new(it)));
    }

    #[cold]
    pub fn hover_refused(&mut self, (cx, of, head): (Cx, TmId, u32), c: &mut Call, all: &[Slot]) {
        let left_out = |it: &&Slot| matches!(it.is, At::Omitted(_) | At::Instance(_));
        let slots = Vec::from_iter(all.iter().filter(left_out).copied());
        let (levels, star) = (self.instance(c).levels(), self.mk(Node::Star));
        let it = Round {
            head,
            of,
            thing: c.head,
            con: c.con.is_some(),
            silent: 0,
            skeleton: 0,
            scope: c.scope,
            terms: vec![star; slots.len()],
            slots,
            values: Vec::new(),
            cod: c.cod,
        };
        self.noted(cx, Noted::Refused(Box::new(it), levels, c.open.clone()));
    }

    fn place_hovered(&self, at: Hovered) -> Place {
        match at {
            Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
            Hovered::Binder(x) => self.tree[x].at,
            Hovered::Token(at) | Hovered::Formula(at) => at,
        }
    }

    /// The values of the arguments, where `terms` has them.
