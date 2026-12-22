












                .collect::<Try<Vec<_>>>()?;
                .fields
                .iter()
                .map(|&x| self.variable(x))
                Err(untold())
                false => other,
                false if methods.iter().any(|it| it.0 == s && it.1) => self.arrow(other, other),
                k,
                known[k] |= told[k].is_some();
                let (former, args) = self.s.tc.m.function(ty);
                let of = self.s.tc.m.along(former, args.to(k), true);
                let path = w.path_type(of, from, at[k]);
                let t = if rec.is_some() { w.lam(None, t) } else { t };
                None => it.ty,
                Ok(w.arrow(path, t))
                self.value(of, Val::NONE)?,
                self.value(v, of)
                Some(_) => (self.s.tc.m).entry_type(ty, antt_values::cube::INDICES, k, earlier),
                told[k] = Some(self.variable(x)?).filter(|&x| self.names(body, x));
                true => motive(self, &over)?,
                Vec::from_iter((0..=it.indices.len()).map(|_| self.a_slot(Slot::Bound, Name(0))));
                w.lam(bodies[at].0.get(j).copied(), t)
                written.get(k).copied().unwrap_or(on),
            (paths.iter().rev()).try_fold(goal, |t, &(k, of, from)| {
            ));
            .filter(|it| it.1.sort == sort);
            .zip(&self.s.tc.m.data(d).cons)
            _ => Err(untold()),
            _ => self.level_of(ty).map(|l| self.mk(Node::Type(l))),
            args.push(over.iter().rev().fold(end, |t, &x| self.lam(Some(x), t)));
            bodies.push((fields, told, body));
            for (k, x) in case.indices.iter().copied().enumerate().chain(is) {
            let (body, mut told) = (self.row(case.body)?, vec![None; known.len()]);
            let at = place(k)?;
            let body = self.here(*body, Typed::Of(it.goal));
            let earlier = |_: &mut _, j| indices.get(j);
            let end = match s == sort {
            let fields = case
            let is = case.is.iter().map(|&x| (indices.len(), x));
            let its = self.level_of(of)?;
            let of = match written.get(k) {
            let over =
            let over = |t, (j, rec): (usize, &Option<_>)| {
            let own = each(self, k, info);
            let same = |w: &mut Self| w.s.tc.m.out().lams(binders(&info.recs) + 1, last);
            let t = w.under(None, t);
            level = self.s.tc.m.level_max(level, its);
            methods.push((con.sort, own.is_none(), own.unwrap_or_else(|| same(self))));
            methods.push((paths.iter().rev()).fold(body, |t, it| self.lam(told[it.0], t)));
            Ok,
            paths.push((
            return Err(Stop::Outside(Outside::DataType));
            return Err(untold());
            return Err(untold());
            self.value(v, Val::NONE).or_else(|_| {
            Some((info.recs.iter().enumerate().rev()).fold(methods[at], over))
            Sort::Kan(l) => Ok(l),
            View::Con(..) | View::Rec(..) | View::Lam(..) | View::Function | View::ExtLam(_) => {
            w.mk(Node::ExtLam(t))
            || self.eliminator(ty, (&|_, _| Ok(into), into, level), each),
            }
            }
            })
            })
            };
            };
            };
        &mut self,
        &mut self,
        (first..).zip(all).map(one).collect()
        (into, level): (Tm, Level),
        (motive, other, level): (&dyn Fn(&mut Self, &[Tm]) -> Try<Tm>, Tm, Level),
        (ty, on): (Val, Tm),
        )?;
        // (each with its place, its type and its start)
        args.extend(methods.iter().map(|it| it.2));
        args.push(on);
        each: &Method,
        each: &Method,
        for (_, told, body) in &bodies {
        for (k, (con, info)) in (0..).zip(data.cons.iter().zip(&data.info().cons)) {
        for (s, it) in (0..).zip(&data.sorts) {
        for case in &it.each {
        for k in (0..known.len()).filter(|&k| known[k]) {
        if data.cons.iter().any(|c| c.dims > 0) {
        let (data, levels, params) = (m.data(d), m.levels_at(ty), m.params(ty));
        let (mut bodies, mut known) = (Vec::new(), vec![false; indices.len() + 1]);
        let (mut level, indices) = (self.level_of(it.goal)?, self.s.tc.m.indices(ty));
        let (mut methods, last) = (Vec::new(), m.out().var(0));
        let (params, indices) = (self.s.tc.m.params(ty), self.s.tc.m.indices(ty));
        let cases = known.map_or_else(
        let each = |w: &mut Writer, k, info: &ConInfo| {
        let goal = self.value(it.goal, Val::NONE)?;
        let head = m.elim_node(d, sort, levels);
        let head = self.s.force(ty);
        let known = self.functions.get(&(ty, into, which)).copied();
        let levels = m.levels(&[m.terms.levels(levels), &[level]].concat());
        let m = &mut *self.s.tc.m;
        let motive = |w: &mut Self, at: &[Tm]| {
        let mut args = self.typed_by(ty, indices.to_vec(), params.len())?;
        let mut args = self.typed_by(ty, params.to_vec(), 0)?;
        let mut methods = Vec::new();
        let mut paths = Vec::new();
        let on = self.row(it.on)?;
        let one = |(k, v)| {
        let other = motive(self, &[&written[..], &[on]].concat())?;
        let own = (0..)
        let own = Vec::from_iter(own.map(|it| it.0));
        let place = |k| own.iter().position(|&it| it == k);
        let stay = Vec::from_iter(paths.iter().map(|it| stays(self, it.2)));
        let stays = |w: &mut Self, t| {
        let ty = self.s.force(it.ty);
        let ty = self.s.force(ty);
        let View::Data(d, sort, ..) = self.s.view(ty) else {
        let View::Data(d, sort, ..) = self.s.view(ty) else {
        let whole = self.eliminator(ty, (&motive, other, level), &each)?;
        let whole = self.taken_apart(ty, whole, on)?;
        let written = self.typed_by(ty, indices.to_vec(), self.s.tc.m.params(ty).len())?;
        match self.s.tc.m.sort_of(self.depth(), ty) {
        match self.s.view(head) {
        Ok(self.app(cases, &args))
        Ok(self.app(head, &args))
        Ok(self.app(whole, &stay))
        self.base.max(self.s.proofs.deepest)
        self.functions.insert((ty, into, which), cases);
        self.marked(PATH, &[of, from, to])
        self.taken_apart(ty, cases, on)
        ty: Val,
        which: (u32, usize),
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
        };
        };
        };
        };
    (fields.len() + fields.iter().flatten().count()) as u32
    ) -> Try<Tm> {
    ) -> Try<Tm> {
    /// A depth above all variables that the search has bound.
    /// Arguments of a type's former, from position `first` on.
    /// motive `other → other` if `each` gives nothing for one of its constructors, else `other`.
    /// The eliminator at its parameters, motives and methods. `motive` is asked at the indices and the element. Another sort has the
    /// The eliminator of `ty` at `on`, into a constant type. Its methods are closed, and written once for each `which`.
    /// The equations that a case knows of the indices and the element stand in the motive, if some case names them.
    /// The level of a type.
    /// The universe in which the type lies.
    fn eliminator(
    fn taken_apart(&mut self, ty: Val, cases: Tm, on: Tm) -> Try<Tm> {
    fn typed_by(&mut self, ty: Val, all: Vec<Val>, first: usize) -> Try<Vec<Tm>> {
    pub(super) fn by_cases(
    pub(super) fn cases(&mut self, it: &Cases) -> Try<Tm> {
    pub(super) fn depth(&self) -> u32 {
    pub(super) fn level_of(&mut self, ty: Val) -> Try<Level> {
    pub(super) fn path_type(&mut self, of: Tm, from: Tm, to: Tm) -> Tm {
    pub(super) fn universe_of(&mut self, ty: Val) -> Try<Tm> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Eliminators: for splits, for empty types, and for functions by cases.
/// How many variables a method binds: the fields, and a hypothesis after each that recurs.
/// The method of a constructor, by its place in the declaration and what is derived from it; none, if it is of another sort.
impl Writer<'_, '_, '_, '_> {
pub(super) fn binders(fields: &[Option<RecInfo>]) -> u32 {
type Method<'f> = dyn Fn(&mut Writer, u32, &ConInfo) -> Option<Tm> + 'f;
use antt_values::data::{ConInfo, RecInfo};
use antt_values::{Level, Name, Node, Sort, Tm, Val, View};
use crate::grind::proof::Cases;
use crate::grind::told::Outside;
use crate::grind::{Stop, Try};
use super::{PATH, Slot, Typed, Writer, untold};
}
}
