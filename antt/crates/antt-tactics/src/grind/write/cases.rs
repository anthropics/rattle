// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eliminators: for splits, for empty types, and for functions by cases.

use super::{PATH, Slot, Typed, Writer, untold};
use crate::grind::proof::Cases;
use crate::grind::told::Outside;
use crate::grind::{Stop, Try};
use antt_values::data::{ConInfo, RecInfo};
use antt_values::{Level, Name, Node, Sort, Tm, Val, View};

/// The method of a constructor, by its place in the declaration and what is derived from it; none, if it is of another sort.
type Method<'f> = dyn Fn(&mut Writer, u32, &ConInfo) -> Option<Tm> + 'f;

/// How many variables a method binds: the fields, and a hypothesis after each that recurs.
pub(super) fn binders(fields: &[Option<RecInfo>]) -> u32 {
    (fields.len() + fields.iter().flatten().count()) as u32
}

impl Writer<'_, '_, '_, '_> {
    /// A depth above all variables that the search has bound.
    pub(super) fn depth(&self) -> u32 {
        self.base.max(self.s.proofs.deepest)
    }

    /// The level of a type.
    pub(super) fn level_of(&mut self, ty: Val) -> Try<Level> {
        match self.s.tc.m.sort_of(self.depth(), ty) {
            Sort::Kan(l) => Ok(l),
            _ => Err(untold()),
        }
    }

    /// The eliminator of `ty` at `on`, into a constant type. Its methods are closed, and written once for each `which`.
    pub(super) fn by_cases(
        &mut self,
        (ty, on): (Val, Tm),
        (into, level): (Tm, Level),
        which: (u32, usize),
        each: &Method,
    ) -> Try<Tm> {
        let ty = self.s.force(ty);
        let known = self.functions.get(&(ty, into, which)).copied();
        let cases = known.map_or_else(
            || self.eliminator(ty, (&|_, _| Ok(into), into, level), each),
            Ok,
        )?;
        self.functions.insert((ty, into, which), cases);
        self.taken_apart(ty, cases, on)
    }

    fn taken_apart(&mut self, ty: Val, cases: Tm, on: Tm) -> Try<Tm> {
        let (params, indices) = (self.s.tc.m.params(ty), self.s.tc.m.indices(ty));
        let mut args = self.typed_by(ty, indices.to_vec(), params.len())?;
        args.push(on);
        Ok(self.app(cases, &args))
    }

    /// The eliminator at its parameters, motives and methods. `motive` is asked at the indices and the element. Another sort has the
    /// motive `other → other` if `each` gives nothing for one of its constructors, else `other`.
    fn eliminator(
        &mut self,
        ty: Val,
        (motive, other, level): (&dyn Fn(&mut Self, &[Tm]) -> Try<Tm>, Tm, Level),
        each: &Method,
    ) -> Try<Tm> {
        let View::Data(d, sort, ..) = self.s.view(ty) else {
            return Err(untold());
        };
        let m = &mut *self.s.tc.m;
        let (data, levels, params) = (m.data(d), m.levels_at(ty), m.params(ty));
        if data.cons.iter().any(|c| c.dims > 0) {
            return Err(Stop::Outside(Outside::DataType));
        }
        let levels = m.levels(&[m.terms.levels(levels), &[level]].concat());
        let head = m.elim_node(d, sort, levels);
        let (mut methods, last) = (Vec::new(), m.out().var(0));
        for (k, (con, info)) in (0..).zip(data.cons.iter().zip(&data.info().cons)) {
            let own = each(self, k, info);
            let same = |w: &mut Self| w.s.tc.m.out().lams(binders(&info.recs) + 1, last);
            methods.push((con.sort, own.is_none(), own.unwrap_or_else(|| same(self))));
        }
        let mut args = self.typed_by(ty, params.to_vec(), 0)?;
        for (s, it) in (0..).zip(&data.sorts) {
            let over =
                Vec::from_iter((0..=it.indices.len()).map(|_| self.a_slot(Slot::Bound, Name(0))));
            let end = match s == sort {
                true => motive(self, &over)?,
                false if methods.iter().any(|it| it.0 == s && it.1) => self.arrow(other, other),
                false => other,
            };
            args.push(over.iter().rev().fold(end, |t, &x| self.lam(Some(x), t)));
        }
        args.extend(methods.iter().map(|it| it.2));
        Ok(self.app(head, &args))
    }

    /// Arguments of a type's former, from position `first` on.
    fn typed_by(&mut self, ty: Val, all: Vec<Val>, first: usize) -> Try<Vec<Tm>> {
        let one = |(k, v)| {
