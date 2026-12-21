// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a fit to instances: the variables that the key does not show, the levels, and the types.

use super::keys::{Fit, Instance, Key, Lemma, Put, Source};
use super::matching::{Lets, Top, Way};
use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Try};
use crate::matcher::{Binds, Key as Named, Vars};
use crate::omega::kit::Numerals;
use antt_values::{BitSet, Level, Node, Set, Sort, Tag, Tm, Val};
use std::rc::Rc;

/// The steps in which to match a variable's type, and to infer a term's type.
const A_LOOK: [u64; 2] = [5_000, 30_000];

type Levels = Vec<(u32, Level)>;

impl Search<'_, '_, '_> {
    /// Whether the case has what the key asks for beside its calls.
    pub fn is_due(&mut self, key: &Key, lemma: &Lemma, fit: &Fit) -> bool {
        let of = |x| self.place(lemma, x).map_or(Some(x), |k| fit.terms[k]);
        let known = key.known_equal.and_then(of);
        known.is_none_or(|x| self.same(fit.at[0], x) || self.of_one_value(x, fit.at[0]))
            && matches!(self.and_the_values(lemma, key, fit), Ok(Some(_)))
    }

    /// The fit, with what [`Key::is`] and [`Key::then`] tell. A term that the key's calls do not show is made, and comes into sight.
    fn and_the_values(&mut self, lemma: &Lemma, key: &Key, fit: &Fit) -> Try<Option<Way>> {
        let (mut shown, twice, closed) = (fit.terms.clone(), true, false);
        for &(side, value) in &key.is {
            let at = key.calls.iter().position(|&it| it == side);
            let term =
                (at.map(|k| fit.at[k])).or_else(|| self.part_at(lemma, (side, Val::NONE), &shown));
            // (ahead of its stage a key makes no new term of unknown value come into sight, at which it could fit again)
            term.into_iter().for_each(|it| self.add(it));
            let form = term.and_then(|it| self.form(it));
            let due = form.is_some() || !self.node(side).holes || self.may_bring_terms(lemma, key);
            if let Some(it) = term.filter(|_| due) {
                self.see(it);
            }
            let Some(form) = form else {
                return Ok(None);
            };
            match self
                .fits(
                    lemma,
                    (value, form),
                    shown,
                    (
                        Lets {
                            told: false,
                            twice,
                            closed,
                            follows: false,
                        },
                        1,
                    ),
                )?
                .pop()
            {
                Some(way) => shown = way,
                None => return Ok(None),
            }
        }
        for &part in &key.then {
            let (f, args) = self.spine(part);
            let Some(f) = self.place(lemma, f).and_then(|k| shown[k]) else {
                return Ok(None);
            };
            let (Top(head, had), mut found) = (self.top(f), None);
            for n in self
                .in_sight_at(Top(head, had + args.len() as u32))
                .to_vec()
            {
                if found.is_none() {
                    let how = (Lets::default(), 1);
                    found = self.fits(lemma, (part, n), shown.clone(), how)?.pop();
                }
            }
            match found {
                Some(way) => shown = way,
                None => return Ok(None),
            }
        }
        Ok(Some(shown))
    }

    /// A part of the lemma at these terms, if they have the right types and tell all that it names but for what the look-up finds.
    pub fn part_at(
        &mut self,
        lemma: &Lemma,
        (part, ty): (N, Val),
        shown: &[Option<N>],
    ) -> Option<N> {
        let mut notes = self.notes_of(lemma, shown);
        let levels = self.or_zero(lemma, &notes.levels);
        let v = self.checked_at(lemma, (part, 0), shown, (&mut notes.terms, &levels))?;
        Some(self.read(v, ty))
    }

    /// The same as a value. The variables before `from` are known to have their types. An earlier one is asked first, since the type
    /// of a later one is computed at it.
    fn checked_at(
        &mut self,
        lemma: &Lemma,
        (part, from): (N, usize),
        shown: &[Option<N>],
        (known, levels): (&mut Vec<(Named, Val)>, &Levels),
    ) -> Option<Val> {
        let at =
            |s: &mut Self, v, known: &[_]| (s.tc).written_in(s.cx, v, &lemma.vars, known, levels);
        let place = |it: (u32, N)| it.0.wrapping_sub(lemma.first) as usize;
        let all = self.holes_in(part).into_iter().map(place);
        let mut all = BitSet::from_iter(all.filter(|&k| k < lemma.args.len()));
        for k in (from..lemma.args.len()).rev() {
            if all.has(k) {
                all = all.or(&lemma.args[k].names);
            }
        }
        for k in all.iter().filter(|&k| k >= from) {
            let (arg, name) = (&lemma.args[k], named(lemma, k));
            // (as it is written, the type may name what it drops)
            let dom = at(self, arg.ty, known).or_else(|| {
                let ty = self.read(arg.ty, Val::NONE);
                at(self, self.shown(ty), known)
            })?;
            match known.iter().find(|it| it.0 == name) {
                Some(&(_, v)) => self.has_the_type(shown[k], v, dom).then_some(())?,
                None => {
                    let asks = arg.in_brackets && !self.tc.names_a_rigid(dom);
                    known.push((name, asks.then(|| self.an_instance_of(dom))??));
                }
            }
        }
        at(self, self.shown(part), known).filter(|&v| !self.tc.names_a_rigid(v))
    }

    /// Adds 0 for the levels that are not given.
    fn or_zero(&mut self, lemma: &Lemma, levels: &Levels) -> Levels {
        let zero = self.tc.m.level_nat(0);
        Vec::from_iter((levels.iter().copied()).chain(lemma.levels.iter().map(|&p| (p, zero))))
    }

    fn notes_of(&mut self, lemma: &Lemma, shown: &[Option<N>]) -> Binds {
        let mut notes = Binds::default();
        for k in lemma.variables() {
            (notes.terms).extend(shown[k].map(|n| (named(lemma, k), self.shown(n))));
        }
        notes.in_a_type = true;
        self.told_by_types(lemma, shown, &mut notes);
        notes
    }

    /// The well-typed instances at a fit: none, one, or a second at other levels.
    pub fn instances_at(&mut self, lemma: &Rc<Lemma>, key: &Key, fit: &Fit) -> Try<Vec<Instance>> {
        let Some(shown) = self.and_the_values(lemma, key, fit)? else {
            return Ok(Vec::new());
        };
        let notes = self.notes_of(lemma, &shown);
        let mut all = Vec::new();
        for (levels, for_levels) in self.levels_for(lemma, key, fit, &notes) {
            let it = self.typed_at(lemma, key, (&shown, &notes), &levels)?;
            all.extend(it.map(|it| Instance { for_levels, ..it }));
        }
        Ok(all)
    }

    /// Adds the variables and levels that the types of the terms tell.
    fn told_by_types(&mut self, lemma: &Lemma, shown: &[Option<N>], notes: &mut Binds) {
        let done = |notes: &Binds| {
            notes.terms.len() == lemma.vars.len() && notes.has_each_of(&lemma.levels)
        };
        let (cx, vars) = (self.cx, Vars::new(&lemma.vars, &lemma.levels, true));
        // (what is put for a type tells its level first)
        for types in [true, false] {
            let mut next = 0;
            while let Some(&(Named::Rigid(l), v)) = notes.terms.get(next).filter(|_| !done(notes)) {
                next += 1;
                let k = (l - lemma.first) as usize;
                let arg = &lemma.args[k];
                let open = (arg.names.iter()).any(|j| notes.of(named(lemma, j)).is_none());
                if types != arg.a_type || !open && notes.has_each_of(&lemma.levels) {
                    continue;
                }
                let ty = match shown[k] {
                    _ if let Some(l) = self.force(arg.ty).as_universe() => {
                        if let (Some((p, 0)), Sort::Kan(at)) =
                            (self.tc.m.terms.atom(l), self.tc.m.sort_of(cx.depth, v))
                            && lemma.levels.contains(&p)
                            && !notes.has_each_of(&[p])
                        {
                            notes.levels.push((p, at));
                            continue;
                        }
                        self.type_in(cx, v)
                    }
                    Some(n) => self.type_of(n).some(),
                    None if !self.is_in_scope(v) => {
                        (self.at_a_look(A_LOOK[1], |s| s.type_in(cx, v))).flatten()
                    }
                    None => (self.tc.a_look(A_LOOK[1], |tc| tc.type_in(cx, v)))
                        .or_broken(&self.broken)
                        .flatten(),
                };
                let Some(ty) = ty else { continue };
                let mut more = notes.clone();
                let fits = |tc: &mut crate::Tc| {
                    tc.instance(cx, vars, (arg.ty, ty), &mut more) && {
                        tc.read_on_late(cx, vars, (arg.ty, ty), &mut more);
                        true
                    }
                };
                if self.tc.a_look(A_LOOK[0], fits).or_broken(&self.broken) == Some(true) {
                    *notes = more;
                }
            }
        }
    }

    /// The levels of the first instance, and maybe of a second, which is marked.
    fn levels_for(
        &mut self,
        lemma: &Lemma,
        key: &Key,
        fit: &Fit,
        notes: &Binds,
    ) -> Vec<(Levels, bool)> {
        if notes.has_each_of(&lemma.levels) {
            return vec![(notes.levels.clone(), false)];
        }
        // (what calls of names tell, and what matches tell)
        let (mut met, mut text) = ([Vec::new(), Vec::new()], true);
        for (&call, &term) in key.calls.iter().zip(&fit.at) {
            let a_match = matches!(self.head(self.spine(call).0), Head::Elim(_));
            met[usize::from(a_match)].extend(self.levels_met(call, term));
            text &= self.node(term).of_the_text;
        }
        let known = self.solved(lemma, (&met[0], text), &notes.levels);
        let known = known.unwrap_or_else(|| notes.levels.clone());
        let mut second = (self.solved(lemma, (&met[1], text), &known)).unwrap_or_default();
        let besides = known[notes.levels.len()..].to_vec();
        let (terms, mut joined) = (self.tc.m.terms, notes.clone());
        let sought = |l| terms.level_pairs(l).any(|it| lemma.levels.contains(&it.0));
        let joins = met[0]
            .iter()
            .filter(|it| terms.atom(it.0).is_none() && sought(it.0));
        joined.joins.extend(joins);
        let first = joined.levels_at_last(self.tc, self.cx, lemma.ty, &lemma.levels, &besides);
        let open = |all: &Levels| lemma.levels.iter().any(|p| all.iter().all(|it| it.0 != *p));
        if second.is_empty() && open(&first) {
            second = self.shown_by_a_hypothesis(lemma, notes, &first);
        }
        let other = open(&first) && !second.is_empty();
        let mut all = vec![(first, false)];
        all.extend(other.then_some((second, true)));
        all
    }

    /// The levels at like places of a call and of the term that it fits.
    fn levels_met(&mut self, call: N, term: N) -> Vec<(Level, Level)> {
        let (mut todo, mut seen, mut met) = (vec![(call, term)], Set::default(), Vec::new());
        while let Some((p, t)) = todo.pop() {
            self.toil(1);
            if !self.node(p).holes || matches!(self.head(p), Head::Hole(_)) || !seen.insert((p, t))
            {
                continue;
            }
            let top = self.top(p);
            let like = ([t].into_iter().chain(self.class_alike(t))).find(|&it| self.top(it) == top);
            let Some(t) = like.filter(|&it| self.kids(it).len() == self.kids(p).len()) else {
                continue;
            };
            let terms = self.tc.m.terms;
            match (self.head(p), self.head(t)) {
                (Head::Const(_, a), Head::Const(_, b))
                | (Head::Data(_, _, a), Head::Data(_, _, b))
                | (Head::Record(_, a), Head::Record(_, b)) => {
                    met.extend(pairs(terms.levels(a), terms.levels(b)));
                }
                (Head::Type(a), Head::Type(b)) => met.push((a, b)),
                (Head::Code(_, a), Head::Code(_, b)) | (Head::Unknown(a), Head::Unknown(b)) => {
                    self.levels_in_texts(a, b, &mut met)
                }
                _ => {}
            }
            todo.extend(self.side_by_side(p, t).into_iter().rev());
        }
        met
    }
