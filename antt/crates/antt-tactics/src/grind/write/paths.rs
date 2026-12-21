// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths. A congruence is its term over the paths of its parts at one dimension. A step is added to a path by a coercion, at
//! either end.

use super::cases::binders;
use super::{Slot, Typed, Writer, untold};
use crate::grind::proof::{Of, P, Pf};
use crate::grind::terms::{Code, Head, N};
use crate::grind::{Search, Try};
use crate::omega::kit::K;
use antt_values::data::ConInfo;
use antt_values::{Kind, Map, Node, Ren, Set, Tm, Val, View};
use std::collections::BTreeMap;

/// At which end of the interval a path, as it is written most cheaply, begins.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    /// its ends convert
    Stays,
    Forth,
    Back,
}

/// A path, and whether it is taken backward.
type Step = (P, bool);

/// The variables that stand in a value for parts that are written by themselves, each with that term; and for each part that moves,
/// its start, its variable and its end.
#[derive(Default)]
struct Holes {
    all: Vec<(Val, Tm)>,
    moved: Vec<(N, Val, N)>,
    /// the whole is taken backward
    back: bool,
}

impl Writer<'_, '_, '_, '_> {
    pub(super) fn is(&self, p: P) -> Pf {
        (self.parted.get(&p)).map_or_else(|| self.s.proofs.row(p).is.clone(), Pf::clone)
    }

    /// Part `k` makes one call with the term, and is written with it so that the two are read back as the call.
    fn goes_with(&self, of: N, k: usize) -> bool {
        match (self.s.head(of), self.s.head(self.s.kid(of, k))) {
            (Head::App, Head::App | Head::Elim(_)) => k == 0,
            (_, head) => matches!(head, Head::Code(Code::Cases, _)),
        }
    }

    /// Notes the congruence anew, so that the path of a part that `goes_with` it is written out with it: as one congruence, or else
    /// step by step.
    pub(super) fn part_out(&mut self, p: P) {
        self.s.probe();
        let Pf::Along(n, all, to) = self.is(p) else {
            return;
        };
        let mut all = all.to_vec();
        // (a path between parts of no known type cannot stand by itself)
        for (k, path) in &mut all {
            let part = self.s.kid(n, *k as usize);
            if !self.goes_with(n, *k as usize) && self.s.type_of(part) == Val::NONE {
                let steps = self.laid_out(*path);
                *path = self.as_one_congruence(&steps, *path).unwrap_or(*path);
            }
        }
        let Some(at) = all.iter().position(|it| self.goes_with(n, it.0 as usize)) else {
            self.parted.insert(p, Pf::Along(n, all.into(), to));
            return;
        };
        let (k, path) = all[at];
        let steps = self.laid_out(path);
        let steps = (self.as_one_congruence(&steps, path)).map_or(steps, |it| self.laid_out(it));
        let Some((&last, front)) = steps.split_last() else {
            all.remove(at);
            self.parted.insert(p, Pf::Along(n, all.into(), to));
            return;
        };
        let (mut each, mut from, ty) = (Vec::new(), n, self.s.type_of(n));
        for &step in front {
            let mut parts = Vec::from_iter(self.s.kids(n).iter().map(|&it| self.s.shown(it)));
            parts[k as usize] = self.s.shown(self.s.ends_of(step).1);
            let next = self.s.rebuilt(n, &parts);
            let next = self.s.read(next, ty);
            let line = Pf::Along(n, [(k, step)].into(), next);
            each.push(self.s.pf(line, Of::Path(from, next)));
            from = next;
        }
        all[at].1 = last;
        let mut whole = Pf::Along(n, all.into(), to);
        if !each.is_empty() {
            each.push(self.s.pf(whole, Of::Path(from, to)));
            (each.iter()).for_each(|&it| _ = self.parted.insert(it, self.is(it)));
            whole = Pf::Trans(each.into());
        }
        self.parted.insert(p, whole);
    }

    /// The steps of the path that move. Its congruences are written out wherever they stand.
    fn laid_out(&mut self, path: P) -> Vec<P> {
        let (mut todo, mut steps) = (vec![(path, false)], Vec::new());
        while let Some((p, back)) = todo.pop() {
            self.s.toil(1);
            if !self.parted.contains_key(&p) {
                self.part_out(p);
            }
            match self.is(p) {
                Pf::Trans(all) if back => todo.extend(all.iter().map(|&q| (q, back))),
                Pf::Trans(all) => todo.extend(all.iter().rev().map(|&q| (q, back))),
                Pf::Sym(q) => todo.push((q, !back)),
                Pf::At(q, ..) if matches!(self.is(q), Pf::Trans(_) | Pf::Sym(_) | Pf::At(..)) => {
                    todo.push((q, back))
                }
                Pf::Refl(_) => {}
                Pf::Along(_, all, _) if all.is_empty() => {}
                is => {
                    let line = if let Pf::At(q, ..) = is { q } else { p };
                    (self.always).extend(matches!(self.is(line), Pf::Along(..)).then_some(line));
                    steps.push(if back { self.s.sym(p) } else { p });
                }
            }
        }
        steps
    }

    fn as_one_congruence(&mut self, steps: &[P], path: P) -> Option<P> {
        let (mut first, mut at, mut parts) = (None, None, BTreeMap::<_, Vec<_>>::new());
        for &step in steps {
            let (p, back) = if let Pf::Sym(q) = self.is(step) {
                (q, true)
            } else {
                (step, false)
            };
            let Pf::Along(a, all, b) = self.is(p) else {
                return None;
            };
            let (start, end) = if back { (b, a) } else { (a, b) };
            // (a conversion may have stood between two steps)
            (at.replace(end).is_none_or(|it| it == start)).then_some(())?;
            let first = *first.get_or_insert(start);
            let form = |n| (self.s.head(n), self.s.kids(n).len());
            let lands = |&(k, q): &(u32, P)| self.s.ends_of(q).1 == self.s.kid(b, k as usize);
            (form(a) == form(first) && form(b) == form(a) && all.iter().all(lands)).then_some(())?;
            for &(k, q) in all.iter() {
                (parts.entry(k).or_default()).push(if back { self.s.sym(q) } else { q });
            }
        }
        let (first, last) = (first?, self.s.ends_of(path).1);
        let all = Vec::from_iter(parts.into_iter().map(|(k, all)| (k, self.s.trans(&all))));
        let it = (self.s).pf(Pf::Along(first, all.into(), last), Of::Path(first, last));
        self.always.insert(it);
        Some(it)
    }

    /// The row is written out in place. One that something else names too is written once, and applied.
    fn opens(&self, p: P, own: P) -> bool {
        p == own || self.uses.get(&p).is_none_or(|&n| n == 1) || self.always.contains(&p)
    }

    fn way(&mut self, (p, back): Step, own: P) -> Way {
        self.s.probe();
        self.s.toil(1);
        match self.is(p) {
            Pf::Refl(_) => Way::Stays,
            Pf::At(q, ..) => self.way((q, back), own),
            Pf::Sym(q) => self.way((q, !back), own),
            Pf::Along(_, all, _) if all.is_empty() => Way::Stays,
            Pf::Along(_, all, _) if self.opens(p, own) => {
                let all = Vec::from_iter(all.iter().map(|it| self.way((it.1, back), own)));
                let first = match back {
                    true => [Way::Back, Way::Forth],
                    false => [Way::Forth, Way::Back],
                };
                (first.into_iter().find(|it| all.contains(it))).unwrap_or(Way::Stays)
            }
            Pf::Field(q, _) if self.opens(p, own) => self.way((q, back), own),
            _ if back => Way::Back,
            _ => Way::Forth,
        }
    }

    /// The path at the dimension `j`, so that its start is at 0; with `back`, its end.
    fn at(&mut self, (p, back): Step, j: Tm, own: P) -> Try<Tm> {
        self.s.probe();
        match self.is(p) {
            Pf::Refl(n) => self.term(n),
            Pf::At(q, ..) if matches!(self.s.proofs.row(q).of, Of::Path(..)) => {
                self.at((q, back), j, own)
            }
            Pf::Sym(q) => self.at((q, !back), j, own),
            Pf::Along(n, all, _) if all.is_empty() => self.term(n),
            Pf::Along(..) if self.opens(p, own) => {
                let mut holes = Holes {
                    back,
                    ..Default::default()
                };
                let v = self.line((p, back), j, own, &mut holes)?;
                self.with_holes(v, &holes)
            }
            Pf::Field(q, k) if self.opens(p, own) => {
                let whole = self.at((q, back), j, own)?;
                self.field(self.s.ends_of(q), whole, k as usize)
            }
            Pf::Line(body, depth, named, paths) if self.opens(p, own) && !back => {
                let mut with = vec![j; (depth - self.base) as usize];
                for &x in named.iter() {
                    with[(self.s.proofs.var(x).level - self.base) as usize] = self.variable(x)?;
                }
                let mut holes = Holes::default();
                for &q in paths.iter() {
                    let t = self.stated_row(q)?;
                    with.push(self.a_slot(Slot::For(t), Default::default()));
                    if let Of::Path(a, b) = self.s.proofs.row(q).of {
                        let at = self.applied_at((q, false), j)?;
                        let x = self.hole(a, at, &mut holes);
                        holes.moved.push((a, x, b));
                    }
                }
                with.push(j);
                let t = self.loosened(body, &with);
                let call =
                    (self.shows_cases(t)).then(|| self.as_a_call(self.s.ends_of(p), &holes.moved));
                (call.flatten()).map_or(Ok(t), |v| self.with_holes(v, &holes))
            }
            _ => self.applied_at((p, back), j),
        }
    }

    fn applied_at(&mut self, (p, back): Step, j: Tm) -> Try<Tm> {
        let p = if back { self.s.sym(p) } else { p };
        let (row, t) = (self.row(p)?, self.stated_row(p)?);
        self.applied.insert(row);
        Ok(self.mk(Node::ExtApp(t, &[j])))
    }

    /// [`Writer::at`] as a value, with a variable in place of each part that is written by itself.
    fn line(&mut self, (p, back): Step, j: Tm, own: P, holes: &mut Holes) -> Try<Val> {
        self.s.probe();
        match self.is(p) {
            Pf::At(q, ..) if matches!(self.is(q), Pf::Along(..)) => {
                self.line((q, back), j, own, holes)
            }
            Pf::Along(n, all, to) if !all.is_empty() && self.opens(p, own) => {
                let (mut parts, before) = (Vec::new(), holes.moved.len());
                for k in 0..self.s.kids(n).len() {
                    parts.push(match all.iter().find(|it| it.0 as usize == k) {
                        Some(it) => self.line((it.1, back), j, own, holes)?,
                        None => self.part(n, k, holes)?,
                    });
                }
                let v = self.s.rebuilt(n, &parts);
                let moved =
                    Vec::from_iter(holes.moved[before..].iter().map(|&(a, x, b)| {
                        match back == holes.back {
                            true => (a, x, b),
                            false => (b, x, a),
                        }
                    }));
                // (a part that stays has a variable too, so the value does not tell which parts move)
                let key = (v, to, moved);
                if let Some(&known) = self.lines.get(&key) {
                    return Ok(known);
                }
                // (a record with a private field is written by the call that made it, if one is known)
                let shut = matches!(self.s.head(n), Head::Rec(_)) && {
                    let ty = self.s.type_head(n);
                    self.s.has_a_private_field(ty)
                };
                let long = (shut || self.waits_on_long_cases(n)) && self.s.ends_of(p).0 == n;
                let call = long.then(|| self.as_a_call((n, to), &key.2)).flatten();
                Ok(*self.lines.entry(key).or_insert(call.unwrap_or(v)))
            }
            Pf::Sym(q) => self.line((q, !back), j, own, holes),
            _ => {
                let ((a, b), t) = (self.s.ends_of(p), self.at((p, back), j, own)?);
                let (n, end) = if back == holes.back { (a, b) } else { (b, a) };
                if let Head::Code(Code::Cases, _) = self.s.head(n) {
                    return Err(untold());
                }
                let t = self.stated(t, Typed::Term(n))?;
                let x = self.hole(n, t, holes);
                holes.moved.push((n, x, end));
                Ok(x)
            }
        }
    }

    /// It is a long match, written out.
    pub(super) fn shows_cases(&self, mut t: Tm) -> bool {
        let terms = self.s.tc.m.terms;
        let long = terms.weight(t) >= 24;
        while let Some(inner) = terms.eliminated(t) {
            t = inner;
        }
        long && matches!(terms.node(t), Node::Elim(..))
    }

    /// The calls that have computed to the term, and the next few to which they unfold, as far as they name no more than the term does.
    pub(super) fn calls_of(&mut self, n: N) -> Vec<Val> {
        let (mut all, own) = (Vec::new(), self.s.shown(n));
        for mut call in self.s.terms.calls.get(&n).cloned().unwrap_or_default() {
            for _ in 0..4 {
                if self.s.tc.m.kind_of(call) != Some(Kind::Call) || all.contains(&call) {
                    break;
                } else if self.s.names_no_more_than(call, own) {
                    all.push(call);
                }
                call = self.s.tc.unfolding(call);
            }
        }
        all
    }

    fn waits_on_long_cases(&self, mut n: N) -> bool {
        while let Head::App | Head::Proj(_) = self.s.head(n) {
            n = self.s.kid(n, 0);
        }
        let long =
            |n| matches!(self.s.head(n), Head::Code(_, t) if self.s.tc.m.terms.weight(t) >= 24);
        matches!(self.s.head(n), Head::Elim(_)) && long(self.s.kid(n, 1))
    }

    /// The line as a call that has computed to the term at which it begins, if the parts that move stand in the call's arguments.
    /// Not under `Means::careful`.
    fn as_a_call(&mut self, (from, to): (N, N), moved: &[(N, Val, N)]) -> Option<Val> {
        (!self.s.how.means.careful).then_some(())?;
        self.calls_of(from).into_iter().find_map(|call| {
            let [line, end] = self.moved_in(call, Err(Val::NONE), moved, &mut Map::default())?;
            let ty = self.s.type_of(from);
            let depth = self.depth() as usize;
            let there = self.s.shown(to);
            let lands = self.s.read(end, ty) == to
                || (self.s.tc).a_look(2_000, |tc| tc.m.conv(depth, ty, end, there)) == Some(true);
            lands.then_some(line)
        })
    }

    /// The value as it is spelled, with the variables of the parts that move, and with their ends. None if no part moves, or if a type
    /// depends on one. `is`: its term, or else its type.
    fn moved_in(
        &mut self,
