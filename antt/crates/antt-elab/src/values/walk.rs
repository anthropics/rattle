// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk of [`Reader`] over the forms of values.

use super::calls::is_elim;
use super::lets::{LetsHere, Variables};
use super::proofs::Proofs;
use super::read::*;
use crate::hash::Map;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{DefId, Ix, MetaId, Name, Tm, TmId};
use antt_text::readback::{Stands, spec_of};
use antt_values::globals::Extension;
use antt_values::{Binder, Kind, Machine, Run, Subst, Tag, Val, View};
use std::collections::{BTreeSet, VecDeque};

/// The parts of a cofibration that have been written, each with its price; and the room of the reading.
type Met<'a> = (Map<Val, (TmId, u64)>, Option<&'a std::cell::Cell<u64>>);

/// Past so many constructors of one field, one inside the other, the reading tries a loop.
const LINKS: u32 = 1 << 12;

/// The parts of a cofibration that have been gone through, with the clauses of those that were met again; and whether one was.
type Listed = (Map<Val, Option<VecDeque<Vec<Val>>>>, bool);

/// A conjunction as it is written, and its solution.
pub(crate) type Clause = (Vec<Val>, Subst);

impl<'h> Reader<'_, 'h> {
    pub(crate) fn quote_in(&mut self, q: Q, v: Val, unf: Unfolding) -> TmId {
        self.with_calls(q, &At::Unknown, v, unf.into()).0
    }

    /// With definitions folded. `solved_except`, `variables`: as in [`How`].
    pub(crate) fn quote_folded(
        &mut self,
        q: Q,
        (ty, v): (Option<Val>, Val),
        solved_except: Option<&[MetaId]>,
        variables: Option<Variables<'_>>,
    ) -> TmId {
        let how = How {
            solved_except,
            variables,
            ..Unfolding::Nothing.into()
        };
        self.with_calls(q, &ty.map_or(At::Unknown, At::Type), v, how)
            .0
    }

    /// The same as a graph, about as large as the value. A form that the type of its place had a hand in writing is written with no help from its place where it is met again.
    pub(crate) fn quote_as_a_graph(&mut self, q: Q, v: Val, unf: How<'_>) -> TmId {
        let written = Written {
            by_places: true,
            ..Written::default()
        };
        self.with_calls(
            q,
            &At::Unknown,
            v,
            How {
                written: Some(&written),
                ..unf
            },
        )
        .0
    }

    /// As a graph, for a caller that asks how a value is written: a λ, a record, a constructor and an `in_s` are read at each place. No hypothesis is written as a call.
    pub(crate) fn quote_to_the_letter(
        &mut self,
        q: Q,
        v: Val,
        kept: &[MetaId],
        (names_through, lets): (Option<&dyn Fn(DefId) -> bool>, Option<LetsHere<'_>>),
    ) -> TmId {
        let written = Written::default();
        let how = How {
            written: Some(&written),
            solved_except: Some(kept),
            names_through,
            variables: lets.map(Variables::OfLets),
            ..Unfolding::Nothing.into()
        };
        self.quote_how(q, v, how)
    }

    /// Through the solutions and the calls that `unf` reads through.
    pub(super) fn read_through(&mut self, v: Val, unf: How<'_>) -> Whnf {
        let through = |r: &mut Self, v| match unf.solved_except {
            Some(kept) => r.through_these(v, kept),
            None => r.force(v),
        };
        let (mut w, mut passed) = (through(self, v), false);
        while let Some(names) = unf.names_through
            && let Some(link) = self.link(w)
        {
            // (What such a definition unfolds to may eliminate another call. If that computes so far that the eliminator fires, what comes of it is written.)
            let fires = |r: &mut Self| link.rest().iter().any(is_elim) && !r.head_form(w.v).stuck();
            passed = names(link.def) || passed && fires(self);
            if !passed {
                break;
            }
            self.step();
            w = self.unfolding(w);
            w = if w.glued || w.v == link.v {
                w
            } else {
                through(self, w.v)
            };
        }
        w
    }

    /// The normal form as it is shown: the own arguments of an eliminator that is stuck are read as they were written.
    pub(crate) fn quote_computed(
        &mut self,
        q: Q,
        v: (Option<Val>, Val),
        calls: &super::calls::WrittenCalls<'_>,
        proofs: Option<&Proofs<'_>>,
    ) -> TmId {
        let own = Written::default();
        let within = (calls.computes_arguments || proofs.is_some()).then(|| Within {
            proofs,
            own: calls.computes_arguments.then_some(&own),
            ..Within::room(u64::MAX)
        });
        let how = How {
            eliminators_as_written: true,
            written_calls: Some(calls),
            within: within.as_ref(),
            ..Unfolding::Everything.into()
        };
        self.quote_whole(q, v, how)
    }

    /// The β-normal form of the closed term `t : ty` under these symbols, with [`LEFT_OUT`] for each value after the first `room`; and whether none was left out.
    /// With `proofs`, these are not computed. To leave a call as it stands, all is computed with calls folded, which is dear. So with `as_data` nothing is folded, and
    /// the answer is `None` unless the value is data, under λs too, with no proof in it.
    pub(crate) fn normal_form(
        &mut self,
        symbols: &[DefId],
        (t, ty): (TmId, TmId),
        room: u64,
        (proofs, as_data): (Option<&Proofs<'_>>, bool),
    ) -> Option<(TmId, bool)> {
        let folded = proofs.is_some() && !as_data;
        (self.m.keeps_folded, self.m.lazily) = (folded, folded);
        self.m.computes_at_length = true;
        let (at, both) = (
            self.holding(symbols),
            super::taken(self.g, self.m, &[t, ty]),
        );
        let ty = self.m.eval_in(at, both[1]);
        let data = proofs.filter(|_| as_data);
        if data.is_some_and(|it| !it.data_holds_none(self, ty)) {
            return None;
        }
        let room = data.filter(|it| it.all_of_data).map_or(room, |_| u64::MAX);
        let within = Within {
            proofs: proofs.filter(|_| folded),
            data_alone: data.map(|_| false.into()),
            // (what is shared is written at each use, and the limit is to bound that)
            price: 1,
            ..Within::room(room.saturating_add(1))
        };
        let how = How {
            within: Some(&within),
            ..Unfolding::Everything.into()
        };
        let v = self.m.eval_in(at, both[0]);
        let read = self.quote_whole(Q::new(0), (Some(ty), v), how);
        let more_than_data = within.data_alone.is_some_and(|it| it.get());
        (!more_than_data).then_some((read, within.room.get() > 0))
    }

    fn quote_whole(&mut self, q: Q, (ty, v): (Option<Val>, Val), how: How<'_>) -> TmId {
        let at = ty.map_or(At::Unknown, At::Type);
        let proofs = how.within.and_then(|it| it.proofs);
        match proofs.filter(|it| it.begins_at(self, q.lvl, |_| ty)) {
            Some(proofs) => proofs.inside(|| self.quote_at_how(q, &at, v, how)),
            None => self.quote_at_how(q, &at, v, how),
        }
    }

    pub(crate) fn quote_how(&mut self, q: Q, v: Val, unf: How<'_>) -> TmId {
        self.quote_at_how(q, &At::Unknown, v, unf)
    }

    pub(crate) fn left_out(&self) -> TmId {
        self.ts.add(Tm::Meta(LEFT_OUT))
    }

    pub(crate) fn quote_at_how(&mut self, q: Q, at: &At<'_>, v: Val, mut unf: How<'_>) -> TmId {
        self.m.meter.probe();
        if let (Some(sharing), false) = (unf.sharing, std::mem::take(&mut unf.in_position)) {
            return self.at_a_position(q, at, v, unf, sharing);
        }
        self.step();
        if self.steps() > q.until {
            return self.left_out();
        }
        if self.m.as_written(v).is_some() {
            return self.cof_within(q, v, unf);
        }
        let v = match (unf.within).map(|within| self.opened_within(q, (at, v), unf, within)) {
            Some(Ok(v)) => v,
            Some(Err(read)) => return read,
            None => v,
        };
        if let Some(room) = match unf.asked {
            Some(asked) => asked.counting.as_ref().map(|_| &asked.room),
            None => unf.written_calls.and_then(|calls| calls.room),
        } && room.replace(room.get().saturating_sub(1)) == 0
        {
            return self.left_out();
        }
        if (unf.asked).is_some_and(|it| it.counting.is_none() && self.tells_nothing(v, it)) {
            return self.ts.add(Tm::Prf);
        }
        let met = unf.written.map(|table| (table, (self.m.open(v), q.lvl)));
        if let Some(&t) = met
            .and_then(|(table, at)| table.terms.borrow().get(&at).copied())
            .as_ref()
        {
            return t;
        }
        let again = met.is_some_and(|(table, at)| table.for_a_place.borrow().contains(&at));
        let at = if again { &At::Unknown } else { at };
        let used_before = unf.written.map(|table| table.by_the_place.get());
        if let Some(x) = self.variable_of_a_let(q, at, v, unf) {
            return x;
        }
        if unf.written_calls.is_some_and(|calls| calls.lets.is_some())
            && let Some(t) = self.a_let(q, at, v, &unf)
        {
            return t;
        }
        // (beneath this value's head nothing stands as this value does, except a Π's result and, in a goal, a Σ's components)
        let as_this = unf;
        unf.calls = unf.calls.map(|_| Stands::Inside);
        let as_it_stands = std::mem::take(&mut unf.as_it_stands);
        let inside = (unf.within.and_then(|it| it.proofs)).map(Proofs::is_inside);
        let w = match (unf.unfolding, unf.written_calls) {
            (Unfolding::Everything, calls) if as_this.calls.is_none() => match calls {
                _ if as_it_stands => self.force_full(v),
                // (a call that stays in a proof)
                Some(_) if inside == Some(true) && v.tag() != Tag::Cell => self.force(v),
                Some(calls) => match self.through_written_calls(q, at, v, unf, calls) {
                    Ok(w) => w,
                    Err(read) => return read,
                },
                None if inside.is_some() => self.force(v),
                None => self.force_full(v),
            },
            (_, calls) => {
                let w = match as_this.calls {
                    Some(stands) => self.simplified(q, v, stands, unf.asked, calls),
                    // (a function of a `where` block computes here)
                    None if q.until < u64::MAX / 4 && self.metas.any_is_solved() => {
                        match self.within((q.until + 1).saturating_sub(self.steps()), |r| {
                            r.read_through(v, unf)
                        }) {
                            Some(w) => w,
                            None => {
                                // (depth shortens an allowance and counts no step, and a cut is known by the steps)
                                let short = (q.until + 1).saturating_sub(self.steps());
                                self.m.meter.tick(super::read::A_STEP * short);
                                return self.left_out();
                            }
                        }
                    }
                    None => self.read_through(v, unf),
                };
                if unf.asked.is_some_and(|asked| asked.own_met.replace(false)) {
                    return self.ts.add(Tm::Prf);
                }
                let calls = calls.filter(|_| unf.asked.is_none());
                let w = match calls.filter(|_| w.glued && as_this.calls.is_none()) {
                    Some(calls) => self.path_that_it_comes_to(w, calls).unwrap_or(w),
                    None => w,
                };
                if let Some(calls) = calls.filter(|_| !as_it_stands)
                    && let Some((read, _)) = self.stuck_as_calls(q, at, w, false, as_this, calls)
                {
                    return read;
                }
                w
            }
        };
        // (a mention that was evaluated once the let's value had been computed is that value)
        if let Some(x) = self.variable_of_a_let(q, at, w.v, unf) {
            return x;
        }
        let t = self.form(q, at, w, (&as_this, &unf));
        let by_its_place = matches!(w.v.tag(), Tag::Lam | Tag::Rec | Tag::Con)
            || matches!(self.m.kind_of(w.v), Some(Kind::ExtLam | Kind::InS));
        if let (Some((table, at)), Some(before)) = (met, used_before) {
            // (a form that types its parts by itself has used nothing of its place)
            if !by_its_place {
                table.by_the_place.set(before);
            }
            if table.by_the_place.get() != before {
                table
                    .for_a_place
                    .borrow_mut()
                    .extend(table.by_places.then_some(at));
            } else if table.by_places || !by_its_place {
                table.terms.borrow_mut().insert(at, t);
            }
        }
        t
    }

    #[inline(never)]
    fn opened_within(
        &mut self,
        q: Q,
        (at, v): (&At<'_>, Val),
        unf: How<'_>,
        within: &Within<'_>,
    ) -> Result<Val, TmId> {
        if let Some(calls) = within.fired {
            return match calls.until.get().is_some_and(|until| self.steps() > until) {
                true => Err(self.left_out()),
                false => self.hypothesis_as_a_call(q, v, unf).map_or(Ok(v), Err),
            };
        }
        self.m.meter.tick_steps(within.price);
        within.room.set(within.room.get().saturating_sub(1));
        if within.room.get() == 0 {
            return Err(self.left_out());
        }
        let Some(proofs) = within.proofs else {
            return Ok(v);
        };
        if proofs.begins_at(self, q.lvl, |r| Proofs::type_of_a_call(r, v)) {
            return Err(proofs.inside(|| self.quote_at_how(q, at, v, unf)));
        }
        let (w, arguments) = proofs.opened(self, q.lvl, v);
        let Some(arguments) = arguments else {
            // (the calls that lead to a stuck value tell how it is shown)
            let by_calls = unf.written_calls.is_some() && !proofs.is_inside();
            return Ok(if by_calls { v } else { w.v });
        };
        let s = self.spine(w.v);
        let proof = proofs.inside(|| self.quote_spine(q, &s, arguments, unf));
        Err(self.quote_frames(q, proof, 0, &s, arguments..usize::MAX, unf))
    }

    fn form(&mut self, q: Q, at: &At<'_>, w: Whnf, (this, unf): (&How<'_>, &How<'_>)) -> TmId {
        let (v, ts) = (w.v, self.ts);
        if let Some(within) = unf.within
            && let Some(more) = &within.data_alone
            && !matches!(v.tag(), Tag::Con | Tag::Con0 | Tag::Rec | Tag::Var)
            && !matches!(self.m.view(v), View::Lam(Binder::Term, _))
            && !Machine::is_literal(v)
        {
            within.room.set(0);
            more.set(true);
            return self.left_out();
        }
        if let (Some(within), Tag::Con | Tag::Rec) = (unf.within, v.tag())
            && within.data_alone.is_some()
        {
            return self.data(q, v, unf, within);
        }
        let form = match self.m.view(v) {
            _ if v.neutral() => {
                let s = self.spine(v);
                if let (Some(Variables::ByPlaces(by)), View::Var(x)) =
                    (unf.variables, self.m.view(s.head))
                    && by.levels.contains(&x)
                {
                    let at = if s.frames.is_empty() {
                        at
                    } else {
                        &At::Unknown
                    };
                    let head = self.written_by_its_caller(q, at, s.head, by);
                    return self.quote_frames(q, head, 0, &s, 0..usize::MAX, *unf);
                }
                let begun = self.begun_by_a_let(q, &s, (this, unf));
                return begun.unwrap_or_else(|| self.quote_spine(q, &s, usize::MAX, *unf));
            }
            View::Con(c, fields) => {
                if let Some(it) = self.literal_at_once(q, v, unf) {
                    return it;
                }
                if self.has_a_share && fields.len() == 1 {
                    self.note_a_successor(self.con(c));
                }
                let links = q.links + u32::from(fields.len() == 1);
                if links > LINKS
                    && let Some(it) = self.links_in_a_loop(q, v, unf)
                {
                    return it;
                }
                let q = Q { links, ..q };
                let one = |(k, x)| self.quote_at_how(q, &at.part(|at| At::Part(at, v, k)), x, *unf);
                let fields = Vec::from_iter(fields.iter().enumerate().map(one));
                return self.constructor_at(self.con(c), &fields);
            }
            View::Rec(labels, fields) => {
                let labels = self.m.terms.labels(labels).iter();
                let one = |(k, (&label, x))| {
                    let (label, part) = (self.name(label), at.part(|at| At::Part(at, v, k)));
                    self.checks_a_field(at, label, unf);
                    (label, self.quote_at_how(q, &part, x, *unf))
                };
                let fields = Vec::from_iter(labels.zip(fields.iter()).enumerate().map(one));
                Tm::Rec(ts.fields(&fields))
            }
            View::Pi(..) => {
                let dom = self.m.pi_dom(v);
                let a = self.quote_how(q, dom, *unf);
                let b = self.codomain(q, v, dom, *this);
                Tm::Pi(self.binder(v), a, b)
            }
            View::Lam(Binder::Term, _) => return self.lambda(q, at, v, unf),
            View::RecTy(labels, types) => {
                let how = if this.calls == Some(Stands::AsAHypothesis) {
                    *unf
                } else {
                    *this
                };
                let (mut q, mut fields, mut earlier) = (q, Vec::new(), Vec::new());
                for (k, &label) in self.m.terms.labels(labels)[..types.len()]
                    .iter()
                    .enumerate()
                {
                    let ty = self
                        .m
                        .entry_type(v, antt_values::FIELDS, k, |_, j| earlier[j]);
                    fields.push((self.name(label), self.quote_how(q, ty, how)));
                    earlier.push(self.m.var(q.lvl as usize, ty));
                    q = q.bind();
                }
                Tm::RecTy(ts.fields(&fields))
            }
            View::Data(..) | View::Record(..) | View::PathCon(..) => {
                return self.quote_apps(q, v, *unf);
            }
            View::Function if self.m.has_lenv(v) && self.m.kind(v) != Kind::Line => {
                let whole = self.m.kind(v) == Kind::Cases;
                let v = if whole { self.m.elim_part(v, None) } else { v };
                return self.quote_apps(q, v, *unf);
            }
            View::Type(l) => Tm::Type(self.level(l)),
            View::Nat(_) | View::Big | View::Char(_) | View::Str => return self.literal(v),
            _ => return self.of_the_cube(q, at, v, *unf),
        };
        ts.add(form)
    }

    /// Constructors and records by a work list, since data can be nested deeper than the stack. Their parts are read with no type.
    #[inline(never)]
    fn data(&mut self, q: Q, whole: Val, unf: &How<'_>, within: &Within<'_>) -> TmId {
        self.m.meter.probe();
        // (with `true`, its parts have been read)
        let (mut todo, mut done) = (vec![(whole, false)], Vec::new());
        while let Some((mut v, read)) = todo.pop() {
            if read {
                let (View::Con(_, parts) | View::Rec(_, parts)) = self.m.view(v) else {
                    unreachable!("data")
                };
                let from = done.len() - parts.len();
                let it = match self.m.view(v) {
                    View::Rec(labels, _) => {
                        let labels = self.m.terms.labels(labels).iter().map(|&it| self.name(it));
                        let fields = Vec::from_iter(labels.zip(done[from..].iter().copied()));
                        self.ts.add(Tm::Rec(self.ts.fields(&fields)))
                    }
                    View::Con(c, _) => self.constructor_at(self.con(c), &done[from..]),
                    _ => unreachable!("data"),
                };
                done.truncate(from);
                done.push(it);
                continue;
            }
            if v != whole {
                self.step();
                v = match self.opened_within(q, (&At::Unknown, v), *unf, within) {
                    Ok(v) => self.head_form(v),
                    Err(left_out) => {
                        done.push(left_out);
                        continue;
                    }
                };
            }
            match (self.literal_at_once(q, v, unf), self.m.view(v)) {
                (Some(it), _) => done.push(it),
                (_, View::Con(_, parts) | View::Rec(_, parts)) => {
                    todo.push((v, true));
                    todo.extend(parts.iter().rev().map(|it| (it, false)));
                }
                // (its variable is named by its type)
                (_, View::Lam(..)) if self.m.is_of_a_rule(self.m.text_in(v)) => {
                    within.room.set(0);
                    within.data_alone.as_ref().inspect(|more| more.set(true));
                    done.push(self.left_out());
                }
                _ => {
                    let w = Whnf { v, glued: false };
                    done.push(self.form(q, &At::Unknown, w, (unf, unf)));
                }
            }
        }
        done[0]
    }

    /// One constructor over itself, which can go on for longer than the stack is deep, where nothing is asked of each link.
    #[inline(never)]
    fn links_in_a_loop(&mut self, q: Q, v: Val, unf: &How<'_>) -> Option<TmId> {
        self.m.meter.probe();
        let plain = unf.unfolding != Unfolding::Everything
            && (unf.within).is_none_or(|it| it.fired.is_some())
            && (unf.asked.is_none() && unf.written_calls.is_none())
            && (unf.calls.is_none() && unf.variables.is_none() && !self.has_a_share);
        let View::Con(c, fields) = self.m.view(v) else {
            return None;
        };
        (plain && fields.len() == 1).then_some(())?;
        let (mut links, mut end) = (1, fields.get(0));
        while self.steps() <= q.until
            && let below = self.read_through(end, *unf).v
            && matches!(self.m.view(below), View::Con(it, _) if it == c)
        {
            self.step();
            (links, end) = (links + 1, self.m.part(below, 0));
        }
        let (con, end) = (self.con(c), self.quote_how(Q { links: 0, ..q }, end, *unf));
        Some((0..links).fold(end, |t, _| self.constructor_at(con, &[t])))
    }

    /// Outside a proof, what comes to a literal is one value: its links are not read, nor a character's proof.
    #[inline(never)]
    fn literal_at_once(&mut self, q: Q, v: Val, unf: &How<'_>) -> Option<TmId> {
        self.m.meter.probe();
        let within =
            (unf.within).filter(|it| it.price > 0 && !it.proofs.is_some_and(Proofs::is_inside))?;
        let View::Con(c, _) = self.m.view(v) else {
            return None;
        };
        let closed = within.data_alone.as_ref().filter(|_| q.lvl == 0);
        let is = |x| self.m.literal_sort(x) == Some(self.m.con_place(c).0);
        let a_number = is(Extension::Nat);
        let a_text = is(Extension::String);
        if !(a_number || a_text || is(Extension::Char) || closed.is_some()) {
            return None;
        }
        match (self.datum(v), closed) {
            (Some(it), _) => Machine::is_literal(it).then(|| self.literal(it)),
            (None, Some(more)) => {
                within.room.set(0);
                more.set(true);
                Some(self.left_out())
            }
            // (links over what is stuck, gone through once; an end that is a literal is read as one)
            (None, None) if a_number || a_text => {
                let (mut links, mut stuck) = (vec![v], 1);
                while let View::Con(_, fields) = self.m.view(links[links.len() - 1])
                    && let Some(below) = fields.iter().last()
                    && links.len() as u64 <= within.room.get()
                {
                    self.step();
                    let first = a_text.then(|| self.datum(fields.get(0)));
                    if first.is_some_and(|it| !it.is_some_and(Machine::is_literal)) {
                        stuck = links.len();
                    }
                    links.push(self.head_form(below));
                }
                if !self.m.is_native(links[links.len() - 1]) {
                    stuck = stuck.max(links.len() - 1);
                }
                let (mut firsts, mut end) = (Vec::new(), v);
                for &link in &links[..stuck] {
                    // (the caller has counted the first; where the room ends, so do the links)
                    if link != v {
                        if within.room.get() <= 1 {
                            break;
                        }
                        self.m.meter.tick_steps(within.price);
                        within.room.update(|it| it - 1);
                    }
                    firsts.push(a_text.then(|| self.quote_how(q, self.m.part(link, 0), *unf)));
                    end = self.m.part(link, usize::from(a_text));
                }
                let (con, end) = (self.con(c), self.quote_how(q, end, *unf));
                let ts = self.ts;
                let link = |t, first: Option<_>| {
                    let fields = Vec::from_iter(first.into_iter().chain([t]));
                    ts.add(Tm::Con(con, ts.args(&fields)))
                };
                Some(firsts.into_iter().rfold(end, link))
            }
            (None, None) => None,
        }
    }

    fn binder(&mut self, closure: Val) -> Name {
        self.name(self.m.terms.binder(self.m.text_in(closure)))
