// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms at closed types for check.rs, by computation: functions by tables, proofs of orders, and refutations.

use super::check::{Hint, Trial};
use super::proof::V;
use super::read::quoted;
use super::sums::added_up;
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::omega::write::{self, Exs};
use antt_values::cube::FIELDS;
use antt_values::value::OPEN;
use antt_values::{Binder, ConId, Cx, DataId, Level, Node, Scope, Tm, Val, View};
use std::collections::BTreeMap;

/// Under more variables than this, a table only tells its rows apart.
const FAR: u32 = 200;

/// Closed values for the subjects, and the closed term that they get.
pub type Row = (Vec<Val>, Tm);

/// What a table ends in: a closed type with its level, and the term for all that no row names.
#[derive(Clone, Copy)]
pub struct End {
    pub ty: Tm,
    pub level: Level,
    pub otherwise: Tm,
    /// the table has only to tell the rows apart
    pub loose: bool,
}

pub fn is_closed(v: Val) -> bool {
    v.flags() & OPEN == 0
}

impl Trial<'_, '_, '_, '_> {
    pub fn mk(&mut self, node: Node) -> Tm {
        self.s.tc.mk(node)
    }

    pub fn force(&mut self, v: Val) -> Val {
        self.s.force(v)
    }

    /// The number, through a row of `suc`.
    pub fn numeral(&mut self, mut v: Val) -> Option<Int> {
        let mut above = Int::ZERO;
        loop {
            v = self.force(v);
            match self.s.view(v) {
                View::Con(_, fields) if fields.is_empty() => return Some(above),
                View::Con(_, fields) => (v, above) = (fields.get(0), &above + &Int::ONE),
                _ => return Some(&self.s.tc.number(v)? + &above),
            }
            self.s.toil(1);
        }
    }

    /// `Unit` at this level.
    pub fn unit(&mut self, level: Level) -> Option<Tm> {
        let tc = &mut *self.s.tc;
        let (unit, levels) = (tc.m.record_id(tc.looks.prim()?.unit), tc.m.levels(&[level]));
        Some(tc.m.reference(Node::Record(unit, levels)))
    }

    /// `compare`, and the type of its answers.
    fn compare(&mut self) -> (Tm, Val) {
        let d = self.s.comparison();
        let (m, zero) = (&mut *self.s.tc.m, Val::nat(0));
        let (ty, at) = (m.def_type(d, self.empty.env.lv), m.run_of(&[zero; 2]));
        let answers = m.along(ty, at, false);
        (self.s.tc.def(d, &[]), self.force(answers))
    }

    /// A proof of `a ≤ b`, which holds.
    pub fn order(&mut self, a: &Int, b: &Int) -> Option<Tm> {
        let high = self.s.tc.numeral(b);
        if a.is_zero() {
            let c = self.s.tc.m.data(self.s.kit.le.0).first_con;
            return Some(self.mk(Node::Con(c, &[high])));
        }
        let (low, answers) = (self.s.tc.numeral(&(a - &Int::ONE)), self.compare().1);
        let lt = self.s.tc.m.data(DataId(self.s.tc.m.aux(answers))).first_con;
        let lt = self.mk(Node::Con(lt, &[]));
        let stays = self.mk(Node::ExtLam(lt));
        Some(
            self.s
                .kit
                .call(self.s.tc, K::CompareLt, &[low, high, stays]),
        )
    }

    /// The eliminator of `ty` at `on`, into a constant type. `method` gives the body for a constructor, under its fields and dimensions,
    /// and is handed an induction hypothesis if there is one that takes no argument.
    fn by_cases(
        &mut self,
        (cx, on, ty): (Cx, Tm, Val),
        end: End,
        method: &mut dyn FnMut(&mut Self, Cx, ConId, &[(Val, Val)], Option<Val>) -> Option<Tm>,
    ) -> Option<Tm> {
        let View::Data(d, sort, lv, args) = self.s.view(ty) else {
            return None;
        };
        let (data, m) = (self.s.tc.m.data(d), &mut *self.s.tc.m);
        let levels = [m.terms.levels(lv.levels()), &[end.level]].concat();
        let levels = m.levels(&levels);
        let (elim, params) = (m.elim_node(d, sort, levels), data.params.len());
        let (mut of, mut written) = (m.function(ty).0, Vec::new());
        for x in args.iter() {
            let pi = m.force(of);
            let dom = m.pi_dom(pi);
            written.push(quoted(m, cx, x, dom)?);
            of = m.pi_cod(pi, x);
        }
        let indices = written.split_off(params);
        for s in &data.sorts {
            written.push(m.out().lams(s.indices.len() as u32 + 1, end.ty));
        }
        for (k, con) in data.cons.iter().enumerate() {
            let (mut inner, mut fields, mut hypothesis) = (cx, Vec::<(Val, Val)>::new(), None);
            let m = &mut *self.s.tc.m;
            for (j, rec) in data.info().cons[k].recs.iter().enumerate() {
                let its = m.entry_type(ty, k as u32, j, |_, i| fields[i].0);
                let (x, h);
                (inner, x) = m.assume_so(inner, its, false);
                fields.push((x, its));
                if let Some(rec) = rec {
                    (inner, h) = m.assume_so(inner, Val::NONE, false);
                    hypothesis = hypothesis.or((rec.doms == 0).then_some(h));
                }
            }
            let terms = inner.depth - cx.depth;
            (0..con.dims).for_each(|_| inner = m.assume(inner, Val::INTERVAL).0);
            let c = ConId(data.first_con.0 + k as u32);
            let body = method(self, inner, c, &fields, hypothesis)?;
            let body = (0..con.dims).fold(body, |it, _| self.mk(Node::ExtLam(it)));
            written.push(self.s.tc.m.out().lams(terms, body));
        }
        written.extend(indices);
        written.push(on);
        Some(self.s.tc.app(elim, &written))
    }

    /// A term of `cx` that goes by the values of the subjects, each of which comes with its type.
    pub fn table(
        &mut self,
        cx: Cx,
        subjects: &[(Val, Val)],
        rows: Vec<Row>,
        end: End,
    ) -> Option<Tm> {
        self.s.descend();
        let Some(first) = rows.first().map(|it| it.1) else {
            return Some(end.otherwise);
        };
        let loose = end.loose || cx.depth > FAR;
        if rows.iter().all(|it| it.1 == first) && (loose || first == end.otherwise) {
            return Some(first);
        }
        let [(on, ty), rest @ ..] = subjects else {
            return (!end.loose).then_some(first);
        };
        let (on, ty) = (*on, self.force(*ty));
        let without =
            |rows: Vec<Row>| Vec::from_iter(rows.into_iter().map(|it| (it.0[1..].to_vec(), it.1)));
        let alike = |it: &Row| self.s.tc.m.conv(0, ty, it.0[0], rows[0].0[0]);
        if loose && is_closed(ty) && rows.iter().all(alike) {
            return self.table(cx, rest, without(rows), end);
        }
        match self.s.view(ty) {
            View::Data(d, ..) if d == self.s.kit.nat.0 => {
                let mut groups = BTreeMap::<Int, Vec<Row>>::new();
                for row in rows {
                    groups.entry(self.numeral(row.0[0])?).or_default().push(row);
                }
                let mut leaves = Vec::new();
                for (n, rows) in groups {
                    leaves.push((n, self.table(cx, rest, without(rows), end)?));
                }
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                self.by_halves(cx, on, &leaves, end)
            }
            View::Data(d, ..) if self.s.tc.m.data(d).cons.iter().all(|c| c.dims == 0) => {
                let mut opened = Vec::new();
                for (values, t) in rows {
                    let head = self.force(values[0]);
                    let (c, fields) = self.s.tc.m.as_con(head)?;
                    opened.push((c, ([&fields.to_vec(), &values[1..]].concat(), t)));
                }
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                self.by_cases((cx, on, ty), end, &mut |it, inner, c, fields, _| {
                    let its = (opened.iter().filter(|row| row.0 == c)).map(|row| row.1.clone());
                    it.table(inner, &[fields, rest].concat(), its.collect(), end)
                })
            }
            View::Record(..) | View::RecTy(..) => {
                let m = &mut *self.s.tc.m;
                let labels = m.terms.labels(m.labels(ty));
                let field = |(k, &l)| (m.proj(on, l), m.field_type(ty, on, k));
                let fields = Vec::from_iter(labels.iter().enumerate().map(field));
                let opened = rows.into_iter().map(|(values, t)| {
                    let own = labels.iter().map(|&l| m.proj(values[0], l));
                    (own.chain(values[1..].iter().copied()).collect(), t)
                });
                let opened = opened.collect();
                self.table(cx, &[&fields, rest].concat(), opened, end)
            }
            _ => self.table(cx, rest, without(rows), end),
        }
    }

    /// A search tree over ascending numerals.
    fn by_halves(&mut self, cx: Cx, on: Tm, leaves: &[(Int, Tm)], end: End) -> Option<Tm> {
        self.s.descend();
        if leaves.is_empty() {
            return Some(end.otherwise);
        }
        let (half, (compare, answers)) = (leaves.len() / 2, self.compare());
        let below = self.by_halves(cx, on, &leaves[..half], end)?;
        let above = self.by_halves(cx, on, &leaves[half + 1..], end)?;
        let at = self.s.tc.numeral(&leaves[half].0);
        let mut each = [below, leaves[half].1, above].into_iter();
        let answer = self.s.tc.app(compare, &[on, at]);
        self.by_cases((cx, answer, answers), end, &mut |_, _, _, _, _| each.next())
