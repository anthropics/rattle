// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of a term: what it comes to as it computes, and its short form by η.

use super::Cc;
use super::graph::{Id, Met, Place, Root, Shape};
use super::shares::{Bound, SMALL};
use antt_values::{Binder, Machine, Map, Node, Set, Tag, Tm, Val, View};

/// How many times in a row constructors are put in by the short try, and where each time may bring instances.
const IN_A_ROW: u32 = 3;

/// How many times in a row they are put in where nothing waits for them, since a term may equal a constructor over itself.
const UNASKED: u8 = 8;
/// How far the openings of one term are followed before the next has its turn.
const FOLLOWED: u32 = 64;

#[derive(Clone, Default)]
pub struct Forms {
    /// of each term, how many times on the way to it constructors were put in for which nothing waited
    unasked: Vec<u8>,
    /// how far in the order of the terms each kind has come: openings, normal forms
    done: [usize; 2],
    /// terms of which a λ or a record value was kept back, since they were only applied or projected
    kept_back: Set<Id>,
    /// those that have come to stand whole since
    due: Vec<Id>,
    /// λs and record values that may be long forms, and the pairs of a long and a short form, with how many have been joined
    long: Vec<Id>,
    pub by_eta: Vec<[Id; 2]>,
    pub joined_by_eta: usize,
    /// the terms with constructors put in that have been looked at
    tried: Set<Tm>,
    /// those of them that were not computed yet, since that was broken off
    unsettled: Set<Id>,
    /// the terms that have computed to a constructor's application, a literal or a record value
    built_by_computing: Set<Id>,
    /// the terms that have gone on with the constructor for which they waited
    went_on: Set<Id>,
    /// of what was made of them, that for which they waited: if it waits for this again, its forms go on
    made_for: Map<Id, Id>,
    /// the terms that may yet do so, of the first so many in order
    may_go_on: Vec<Id>,
    listed: usize,
    /// of a term, what was last made of it, or the field to which it was joined
    pub went_to: Map<Id, Id>,
    /// the calls whose head forms have been computed
    forced: Set<Id>,
    /// the calls that have been opened, each with what it came to
    opened: Map<Id, Option<Id>>,
    /// of a term whose head form is known, the terms for whose constructors it waits
    waits_on: Map<Id, Vec<Id>>,
}

/// What took too long, which no try undoes.
#[derive(Default)]
pub struct InVain {
    /// the terms whose evaluation was broken off, each with the steps that it had
    broken_off: Map<Tm, u64>,
    /// the values that were not read, and whether in normal form
    unread: Set<(Val, bool)>,
}

/// What holds while constructors are put in once.
#[derive(Default)]
struct Pass {
    /// what is written for a term, as a head or not
    put: Map<(Id, bool), Tm>,
    goes_on_by: Map<Id, Option<Id>>,
    shows: Map<(Id, Id), bool>,
    /// the classes of terms that have gone on, each with the class for which they waited
    served: Set<[Id; 2]>,
}

impl Forms {
    pub fn went_on(&self, n: Id) -> bool {
        self.went_on.contains(&n)
    }

    pub fn is_opened(&self, n: Id) -> bool {
        self.opened
            .get(&n)
            .is_some_and(|it| it.is_some_and(|it| it != n))
    }

    pub fn stands_whole(&mut self, n: Id) {
        if self.kept_back.remove(&n) {
            self.due.push(n);
        }
    }
}

/// Of an eliminator at a call: what it comes to at the call's head form. The forms on the way there are the call's own.
fn past_a_match(m: &mut Machine, whole: Val) -> Option<Val> {
    let (mut frames, mut v) = (Vec::new(), m.open(whole));
    loop {
        frames.push(v);
        v = match m.view(v) {
            View::App(on, _) | View::Proj(on, _) => m.open(on),
            View::Elim(_, on, ..) => break Some(m.force(on)),
            _ => break None,
        };
    }
    .map(|on| (frames.into_iter().rev()).fold(on, |on, frame| m.replay(frame, on)))
}

impl Cc<'_, '_, '_> {
    /// Runs `work` on this share, if some of it is left.
    pub fn on_share<T>(&mut self, share: Bound, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        if self.shares.left(share) == 0 {
            self.shares.met(share);
            return None;
        }
        let from = self.tc.steps();
        let done = work(self);
        self.shares.took(share, self.tc.steps() - from);
        Some(done)
    }

    /// One evaluation, which is broken off in the short try, or where patience has a bound. It must change nothing but values.
    pub fn evaluation<T>(&mut self, n: Id, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let small = self.shares.small.then_some(SMALL);
        let Some(steps) = small.or(self.shares.patience) else {
            return Some(work(self));
        };
        // (what has been broken off is not begun again on as little)
        let t = self.s.graph[n].term;
        let again = (self.in_vain.broken_off.get(&t)).is_none_or(|&at| steps > 2 * at);
        let done = again.then(|| crate::tc::within(self, |cc| cc.tc, steps, work));
        if let Some(None) = done {
            self.in_vain.broken_off.insert(t, steps);
        }
        let done = done.flatten();
        match (&done, small) {
            (Some(_), _) => {}
            (None, Some(_)) => self.shares.ran_out = true,
            (None, None) => self.shares.lost_patience = true,
        }
        done
    }

    /// The terms from `before` on have come of `n`.
    fn came_of(&mut self, n: Id, before: usize, unasked: u8) {
        let all = &mut self.s.forms.unasked;
        all.resize(before.max(all.len()), 0);
        all.resize(self.s.graph.len(), all[n.ix()] + unasked);
    }

    /// Takes `v`, to which the term computes, into sight as one with it. `whole`: in normal form.
    pub fn has_the_form(&mut self, n: Id, v: Val, whole: bool) -> Option<Id> {
        if matches!(v.tag(), Tag::Lam | Tag::Rec) && !self.s.graph[n].whole {
            self.s.forms.kept_back.insert(n);
            return None;
        }
        // (a long form can wait for the means that come later, if there are such)
        let waits = self.shares.small && !self.for_search;
        let most = if waits { SMALL } else { Bound::OneForm.most() };
        let ty = Some(self.ty(n)).filter(|&it| it != Val::DEAD);
        let ty = ty.unwrap_or(Val::NONE);
        let long = self.in_vain.unread.contains(&(v, whole));
        let read = (!long).then(|| self.tc.normal_within(most, self.cx, (v, ty), whole));
        let Some(t) = read.flatten() else {
            if waits && !long {
                self.shares.ran_out = true;
            } else {
                self.in_vain.unread.insert((v, whole));
                self.shares.met(Bound::OneForm);
            }
            return None;
        };
        let place = if self.s.graph[n].whole {
            Place::At(ty)
        } else {
            Place::Head
        };
        let met = if whole { Met::Normal } else { Met::Written };
        let before = self.s.graph.len();
        let form = self.take(t, place, met);
        self.came_of(n, before, 0);
        if self.s.graph.is_built(form) {
            self.s.forms.built_by_computing.insert(n);
        }
        self.computes(n, form);
        Some(form)
    }

    /// A term with constructors put in may compute with no call to open.
    fn settles(&mut self, n: Id) -> Option<Id> {
        self.s.forms.unsettled.contains(&n).then_some(())?;
        let v = self.evaluation(n, |cc| {
            let v = cc.val(n);
            cc.tc.fold_calls(v)
        })?;
        let form = self.has_the_form(n, v, false);
        if form.is_some() || !(self.shares.small && self.shares.ran_out) {
            self.s.forms.unsettled.remove(&n);
        }
        form.filter(|&it| it != n)
    }

    /// Whether it is a call that lacks arguments, by the text of its definition.
    fn lacks_arguments(&mut self, n: Id) -> bool {
        let m = &mut *self.tc.m;
        let (head, args) = m.terms.applied(self.s.graph[n].term);
        let body = (m.terms.def(head)).and_then(|(d, _)| m.body_text(d, self.cx.held()));
        body.is_some_and(|it| m.terms.lams(it).0 as usize > args.len())
    }

    /// Whether the term itself, and not only a part of it, may come to another.
    fn computes_itself(&mut self, n: Id) -> bool {
        let it = &self.s.graph[n];
        if !it.may_compute
            || it.normal == Some(n)
            || matches!(it.shape, Shape::Con(_) | Shape::Rec(_))
        {
            return false;
        }
        if !it.whole && self.lacks_arguments(n) {
            self.s.forms.kept_back.insert(n);
            return false;
        }
        true
    }

    /// The next form of a call.
    pub fn opens(&mut self, n: Id) -> Option<Id> {
        if let Some(&known) = self.s.forms.opened.get(&n) {
            return known;
        }
        if self.s.forms.unsettled.contains(&n) {
            return self.settles(n);
        }
        self.computes_itself(n).then_some(())?;
        let v = self.val(n);
        self.tc.called(v)?;
        let next = self.evaluation(n, |cc| {
            let v = past_a_match(cc.tc.m, v).unwrap_or_else(|| cc.tc.unfolding(v));
            cc.tc.fold_calls(v)
        })?;
        let form = self.has_the_form(n, next, false);
        if form.is_some()
            || !(self.s.forms.kept_back.contains(&n) || self.shares.small && self.shares.ran_out)
        {
            self.s.forms.opened.insert(n, form);
        }
        form
    }

    /// The head form of its value.
    pub fn head_form(&mut self, n: Id) -> Option<Val> {
        let v = self.val(n);
        let head = self.evaluation(n, |cc| cc.tc.m.force(v))?;
        self.s.forms.forced.insert(n);
        Some(head)
    }

    /// Its head form, with the calls in its parts folded.
    pub fn at_its_head(&mut self, n: Id) -> Option<Id> {
        if self.s.forms.unsettled.contains(&n) {
            return self.settles(n);
        }
        self.computes_itself(n).then_some(())?;
        self.val(n).waits().then_some(())?;
        let head = self.head_form(n)?;
        self.has_the_form(n, head, false)
    }

    pub fn normalizes(&mut self, n: Id) -> Option<Id> {
        if let known @ Some(_) = self.s.graph[n].normal {
            return known;
        }
        (self.computes_itself(n) && !self.s.graph.too_long.contains(&n)).then_some(())?;
        let opened = self.s.forms.opened.get(&n).copied().flatten();
        if let Some(end) = opened.filter(|&it| !self.s.graph[it].may_compute) {
            self.s.forms.waits_on.insert(n, Vec::new());
            return Some(*self.s.graph[n].normal.insert(end));
        }
        let v = self.val(n);
        let whole = matches!(self.s.graph[n].shape, Shape::Whole | Shape::Cases(_));
        (whole || v.waits()).then_some(())?;
        let head = self.head_form(n)?;
        let form = self.has_the_form(n, head, true)?;
        self.s.graph[n].normal = Some(form);
        Some(form)
    }

    /// One kind of computing, for each term that has not had it, parts first, until the sides are joined or the share is spent.
    fn each_term(&mut self, kind: usize, share: Bound) -> bool {
        let mut followed = Vec::new();
        loop {
            let next = self.s.graph.order.get(self.s.forms.done[kind]);
            let Some((n, deep)) = followed.pop().or(next.map(|&it| (it, 0))) else {
                return false;
            };
            let work = |cc: &mut Self| match kind {
                0 => cc.opens(n),
                _ => cc.normalizes(n),
            };
            let (ran_out, before) = (self.shares.ran_out, self.s.graph.order.len());
            match self.on_share(share, work) {
                None => return false,
                Some(None) if self.shares.ran_out && !ran_out => return false,
                Some(Some(_)) if self.close() => return true,
                Some(_) => self.s.forms.done[kind] += usize::from(deep == 0),
            }
            if kind == 0 && deep < FOLLOWED {
                let new = self.s.graph.order[before..].iter().rev();
                followed.extend(new.map(|&it| (it, deep + 1)));
            }
            for n in std::mem::take(&mut self.s.forms.due) {
                self.s.graph.order.push(n);
            }
        }
    }

    /// If two constructors of one type have been joined, the laws spare the normal forms. Whether the sides are joined.
    fn two_constructors_clash(&mut self) -> bool {
        let (s, m) = (&self.s, &*self.tc.m);
        if s.laws.on || self.for_search || self.an_entry_waits() {
            return false;
        }
        let constructor = |&n: &Id| match s.graph[n].shape {
            Shape::Con(c) => Some((m.con_ref(c).data, c)),
            _ => None,
        };
        let clash = |class: Id| {
            let mut all = s.classes.built(class).iter().filter_map(constructor);
            (all.next()).is_some_and(|first| all.any(|it| it.0 == first.0 && it != first))
        };
        let mut seen = Set::default();
        let classes = s.classes.met.iter().map(|&it| s.classes.root(it));
        if !classes.filter(|&it| seen.insert(it)).any(clash) {
            return false;
        }
        self.s.laws.on = true;
        self.close()
    }

    /// The three kinds of computing, in order, on what is left of their shares. Whether the sides are joined.
    /// The terms of a new instance get them too.
    pub fn computes_all(&mut self) -> bool {
        loop {
            let before = self.instances();
            if self.computes_in_order() {
                return true;
            }
            if before == self.instances() || self.shares.small && self.shares.ran_out {
                return false;
            }
        }
    }

    fn computes_in_order(&mut self) -> bool {
        let few = self.shares.small || self.an_entry_waits();
