




















                            it.against(inner, x, its, &[])
                            let x = quoted(it.s.tc.m, inner, x, Val::NONE)?;
                            return quoted(it.s.tc.m, inner, h, Val::NONE);
                        (plain.filter(|it| it.1.is_none())).find_map(|(&(x, its), _)| {
                        if let Some(h) = hypothesis {
                        let plain = fields.iter().zip(&it.s.tc.m.con_of(c).3.recs);
                        return no;
                        }
                        })
                    &mut |it, inner, c, fields, hypothesis| {
                    (cx, it, ty),
                    (inner, h) = m.assume_so(inner, Val::NONE, false);
                    (own.chain(values[1..].iter().copied()).collect(), t)
                    (p.0 == v.0).then_some(())?;
                    [] => (self.value(dom, Hint::Nth(0))?, binders),
                    [first, rest @ ..] => (self.of_a_binder(*first, dom)?, rest),
                    all_told &= is_closed(its);
                    end,
                    groups.entry(self.numeral(row.0[0])?).or_default().push(row);
                    hypothesis = hypothesis.or((rec.doms == 0).then_some(h));
                    if let no @ Some(_) = self.against(cx, field, its, binders) {
                    it.table(inner, &[fields, rest].concat(), its.collect(), end)
                    leaves.push((n, self.table(cx, rest, without(rows), end)?));
                    let (c, fields) = self.s.tc.m.as_con(head)?;
                    let (its, field) = (self.force(its), self.mk(Node::Proj(it, label)));
                    let head = self.force(values[0]);
                    let its = (opened.iter().filter(|row| row.0 == c)).map(|row| row.1.clone());
                    let its = self.s.tc.m.field_type(ty, whole, k);
                    let moved = self.mk(Node::Coe([r, s, along, x]));
                    let own = labels.iter().map(|&l| m.proj(values[0], l));
                    let x = self.value(from, Hint::Nth(0))?;
                    level,
                    level: m.level_succ(level),
                    loose: false,
                    loose: true,
                    m.assume_so(self.empty, of, false),
                    opened.push((c, ([&fields.to_vec(), &values[1..]].concat(), t)));
                    otherwise: no,
                    otherwise: no,
                    quoted(m, self.empty, of, Val::NONE)?,
                    quoted(self.s.tc.m, self.empty, v, its)?
                    return no;
                    self.against(cx, moved, to, &[])
                    self.table(inner, &[(x, of)], vec![(vec![a], yes), (vec![b], no)], end)?;
                    told[k] = Some(v);
                    ty,
                    ty: no,
                    work.extend(p.1.iter().zip(v.1.iter()).filter(|it| !is_closed(it.0)));
                    }
                    },
                (!all_told).then_some(None)?
                ([(zero, one, a, b), (one, zero, b, a)].into_iter()).find_map(|(r, s, from, to)| {
                (inner, x) = m.assume_so(inner, its, false);
                );
                );
                .call(self.s.tc, K::CompareLt, &[low, high, stays]),
                .kit
                // (any two elements of ⊥ are equal, so the boundary of a path holds)
                // (only where a field names another can a proof of the denial do better)
                _ => return Some(&self.s.tc.number(v)? + &above),
                fields.push((x, its));
                for (k, &label) in labels.iter().enumerate() {
                for (n, rows) in groups {
                for (values, t) in rows {
                for row in rows {
                if let Some(k) = open.iter().position(|&x| x == p) {
                if let Some(rec) = rec {
                if no.is_some() || !info.cons.iter().any(|c| c.dependent.contains(&true)) {
                let ((inner, x), dom) = (
                let (a, b) = (self.numeral(args.get(0))?, self.numeral(args.get(1))?);
                let (applied, value) = (self.s.tc.app(it, &[x]), self.eval(x));
                let (labels, whole) = (m.terms.labels(m.labels(ty)), m.eval_in(cx.env, it));
                let (no, level) = (self.s.kit.bottom.1, self.s.tc.m.level_nat(0));
                let (p, v) = (self.force(p), self.force(v));
                let (path, i) = (self.s.tc.m.shift(it, 1), self.mk(Node::Var(0)));
                let (x, h);
                let (x, rest) = match binders {
                let [of, a, b] = self.s.path_of(ty)?;
                let along = self.mk(Node::ExtApp(path, &[i]));
                let along = self.s.tc.app(along, &[x]);
                let at = binders.first().and_then(|&x| self.of_a_binder(x, dom));
                let cod = self.s.tc.m.pi_cod(ty, value);
                let dom = self.s.tc.m.pi_dom(ty);
                let dom = self.s.tc.term_pi(of)?.0;
                let end = End {
                let end = End {
                let ends = [m.pi_cod(of, value), m.app(a, value), m.app(b, value)];
                let field = |(k, &l)| (m.proj(on, l), m.field_type(ty, on, k));
                let fields = Vec::from_iter(labels.iter().enumerate().map(field));
                let info = self.s.tc.m.data(d).info();
                let its = m.entry_type(ty, k as u32, j, |_, i| fields[i].0);
                let its = self.s.tc.m.entry_type(ty, at, k, |_, j| open[j]);
                let labels = m.terms.labels(m.labels(ty));
                let level = self.s.tc.m.level_nat(0);
                let line = self.s.tc.app(tells, &[along]);
                let m = &mut *self.s.tc.m;
                let m = &mut *self.s.tc.m;
                let m = &mut *self.s.tc.m;
                let m = &mut *self.s.tc.m;
                let mut all_told = true;
                let mut groups = BTreeMap::<Int, Vec<Row>>::new();
                let mut leaves = Vec::new();
                let mut opened = Vec::new();
                let no = self.by_cases(
                let no = self.s.kit.bottom.1;
                let none = self.s.tc.m.out().labels(&[]);
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                let on = quoted(self.s.tc.m, cx, on, Val::NONE)?;
                let opened = opened.collect();
                let opened = rows.into_iter().map(|(values, t)| {
                let rest = binders.get(1..).unwrap_or_default();
                let tells =
                let tells = self.mk(Node::Lam(Binder::Term, tells));
                let tells = self.mk(Node::The(typed, tells));
                let tt = self.mk(Node::Rec(none, &[]));
                let ty = self.mk(Node::Type(level));
                let typed = self.mk(Node::Pi(dom, ty));
                let value = self.eval(x);
                let x = at.or_else(|| self.value(dom, Hint::Nth(0)))?;
                let yes = self.unit(level)?;
                None
                None => self.value(its, hint(k))?,
                open.push(self.s.tc.rigid(its).1);
                return (a > b).then(|| self.no_order(a, b, it));
                return self.against(cx, applied, cod, rest);
                return self.apart(cx, along, [of, a, b], binders);
                self.apart(cx, along, ends, rest)
                self.by_cases((cx, on, ty), end, &mut |it, inner, c, fields, _| {
                self.by_halves(cx, on, &leaves, end)
                self.table(cx, &[&fields, rest].concat(), opened, end)
                Some(_) => return None,
                Some(self.mk(Node::Coe([zero, one, line, tt])))
                Some(v) if self.s.tc.is_of(self.empty, v, its) => {
                View::Con(_, fields) => (v, above) = (fields.get(0), &above + &Int::ONE),
                View::Con(_, fields) if fields.is_empty() => return Some(above),
                }
                }
                }
                }
                }
                }
                }
                }
                } else if let (Some(p), Some(v)) = (self.s.tc.m.as_con(p), self.s.tc.m.as_con(v)) {
                })
                })
                });
                };
                };
                };
            (0..con.dims).for_each(|_| inner = m.assume(inner, Val::INTERVAL).0);
            _ => None,
            _ => self.table(cx, rest, without(rows), end),
            _ => {
            for (j, rec) in data.info().cons[k].recs.iter().enumerate() {
            for k in 0..told.len() {
            let (mut inner, mut fields, mut hypothesis) = (cx, Vec::<(Val, Val)>::new(), None);
            let body = (0..con.dims).fold(body, |it, _| self.mk(Node::ExtLam(it)));
            let body = method(self, inner, c, &fields, hypothesis)?;
            let c = ConId(data.first_con.0 + k as u32);
            let c = self.s.tc.m.data(self.s.kit.le.0).first_con;
            let denial = self.mk(Node::Pi(from, no));
            let dom = m.pi_dom(pi);
            let from = quoted(self.s.tc.m, self.empty, ty, Val::NONE)?;
            let goal = self.eval(denial);
            let hint = hint(self, k);
            let its = self.s.tc.m.entry_type(ty, at, k, |_, j| values[j]);
            let its = self.s.tc.m.entry_type(ty, FIELDS, k, |_, j| values[j]);
            let m = &mut *self.s.tc.m;
            let mut work = Vec::from_iter(target.zip(indices.iter()));
            let no = self.mk(Node::The(denial, no));
            let no = self.proved(goal)?;
            let no = self.s.kit.bottom.1;
            let pi = m.force(of);
            let t = match told {
            let target = (info.target.iter()).map(|&t| self.s.tc.m.eval_with(scope, &open, t));
            let terms = inner.depth - cx.depth;
            level,
            loose: false,
            match self.s.view(v) {
            of = m.pi_cod(pi, x);
            otherwise: ty,
            return (!end.loose).then_some(first);
            return None;
            return None;
            return self.table(cx, rest, without(rows), end);
            return Some(end.otherwise);
            return Some(end.otherwise);
            return Some(first);
            return Some(self.mk(Node::Con(c, &[high])));
            self.s
            self.s.toil(1);
            Some(self.s.tc.app(no, &[it]))
            terms.push(self.value(its, hint)?);
            terms.push(t);
            ty,
            v = self.force(v);
            values.push(self.eval(t));
            values.push(self.eval(terms[k]));
            View::Data(d, ..) if d == self.s.kit.bottom.0 => return Some(it),
            View::Data(d, ..) if d == self.s.kit.nat.0 => {
            View::Data(d, ..) if self.s.tc.m.data(d).cons.iter().all(|c| c.dims == 0) => {
            View::Data(d, ..) if self.s.tc.m.indices(ty).is_empty() => {
            View::Data(d, _, _, args) if d == self.s.kit.le.0 => {
            View::Ext(..) => {
            View::Pi(..) => {
            View::Pi(..) => {
            View::Record(..) | View::RecTy(..) => {
            View::Record(..) | View::RecTy(..) => {
            View::Type(_) => {
            while let Some((p, v)) = work.pop() {
            written.push(m.out().lams(s.indices.len() as u32 + 1, end.ty));
            written.push(quoted(m, cx, x, dom)?);
            written.push(self.s.tc.m.out().lams(terms, body));
            |rows: Vec<Row>| Vec::from_iter(rows.into_iter().map(|it| (it.0[1..].to_vec(), it.1)));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            };
        &mut self,
        &mut self,
        &mut self,
        (cx, on, ty): (Cx, Tm, Val),
        (indices.is_empty() || m.conv_ty(0, whole, ty)).then(|| self.mk(Node::Con(c, &terms)))
        (self.s.tc.def(d, &[]), self.force(answers))
        )
        at_once.or_else(|| {
        cx: Cx,
        else {
        end: End,
        end: End,
        for (k, con) in data.cons.iter().enumerate() {
        for (k, told) in told.into_iter().enumerate() {
        for k in 0..self.s.tc.m.tele(ty, FIELDS).len() {
        for s in &data.sorts {
        for x in args.iter() {
        hint: &mut dyn FnMut(&mut Self, usize) -> Hint,
        if !indices.is_empty() {
        if a.is_zero() {
        if leaves.is_empty() {
        if loose && is_closed(ty) && rows.iter().all(alike) {
        if rows.iter().all(|it| it.1 == first) && (loose || first == end.otherwise) {
        is_closed(ty).then_some(())?;
        let (data, m) = (self.s.tc.m.data(d), &mut *self.s.tc.m);
        let (elim, params) = (m.elim_node(d, sort, levels), data.params.len());
        let (half, (compare, answers)) = (leaves.len() / 2, self.compare());
        let (low, answers) = (self.s.tc.numeral(&(a - &Int::ONE)), self.compare().1);
        let (m, made) = (&mut *self.s.tc.m, info.target.iter());
        let (m, zero) = (&mut *self.s.tc.m, Val::nat(0));
        let (mut of, mut written) = (m.function(ty).0, Vec::new());
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        let (mut told, mut open) = (vec![None; con.fields.len()], Vec::new());
        let (on, ty) = (*on, self.force(*ty));
        let (params, indices) = (self.s.tc.m.params(ty), self.s.tc.m.indices(ty));
        let (ty, at) = (m.def_type(d, self.empty.env.lv), m.run_of(&[zero; 2]));
        let (unit, levels) = (tc.m.record_id(tc.looks.prim()?.unit), tc.m.levels(&[level]));
        let (View::Data(_, _, lv, _), (_, _, con, info)) = (self.s.view(ty), self.s.tc.m.con_of(c))
        let [(on, ty), rest @ ..] = subjects else {
        let [a, b] = [a, b].map(|n| exs.mk(write::Node::Num(n)));
        let [zero, one] = [Node::Zero, Node::One].map(|r| self.mk(r));
        let above = self.by_halves(cx, on, &leaves[half + 1..], end)?;
        let alike = |it: &Row| self.s.tc.m.conv(0, ty, it.0[0], rows[0].0[0]);
        let answer = self.s.tc.app(compare, &[on, at]);
        let answers = m.along(ty, at, false);
        let at = self.s.tc.m.con_ref(c).at;
        let at = self.s.tc.numeral(&leaves[half].0);
        let at_once = match self.s.view(ty) {
        let below = self.by_halves(cx, on, &leaves[..half], end)?;
        let d = self.s.comparison();
        let end = End {
        let high = self.s.tc.numeral(b);
        let indices = written.split_off(params);
        let labels = self.s.tc.m.labels(ty);
        let level = m.sort_of(cx.depth, into).level().ok()?;
        let levels = [m.terms.levels(lv.levels()), &[end.level]].concat();
        let levels = m.levels(&levels);
        let loose = end.loose || cx.depth > FAR;
        let lt = self.mk(Node::Con(lt, &[]));
        let lt = self.s.tc.m.data(DataId(self.s.tc.m.aux(answers))).first_con;
        let m = &mut *self.s.tc.m;
        let made = Vec::from_iter(made.map(|&t| m.eval_with(scope, &values, t)));
        let mut above = Int::ZERO;
        let mut each = [below, leaves[half].1, above].into_iter();
        let mut exs = Exs::default();
        let no = added_up(self.s.tc, &mut self.s.kit, &exs, &[(false, a, b, 1)]).term;
        let of = self.force(of);
        let scope = self.s.tc.m.push_all(Scope::empty(lv), params.iter());
        let Some(first) = rows.first().map(|it| it.1) else {
        let stays = self.mk(Node::ExtLam(lt));
        let tc = &mut *self.s.tc;
        let ty = m.shift(ty, 1);
        let ty = quoted(m, cx, into, Val::NONE)?;
        let ty = self.force(ty);
        let View::Data(d, sort, lv, args) = self.s.view(ty) else {
        let whole = m.like(ty, m.parts(ty).to(2 + params.len()).iter().chain(made));
        let without =
        loop {
        match self.s.view(of) {
        match self.s.view(ty) {
        method: &mut dyn FnMut(&mut Self, Cx, ConId, &[(Val, Val)], Option<Val>) -> Option<Tm>,
        rows: Vec<Row>,
        self.by_cases((cx, answer, answers), end, &mut |_, _, _, _, _| each.next())
        self.by_cases((cx, no, empty), end, &mut |_, _, _, _, _| None)
        self.has_steps()?;
        self.s.descend();
        self.s.descend();
        self.s.descend();
        self.s.descend();
        self.s.force(v)
        self.s.tc.app(no, &[it])
        self.s.tc.mk(node)
        Some(
        Some(self.mk(Node::Rec(labels, &terms)))
        Some(self.s.tc.app(elim, &written))
        Some(tc.m.reference(Node::Record(unit, levels)))
        subjects: &[(Val, Val)],
        ty: Val,
        written.extend(indices);
        written.push(on);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
        };
        };
        };
        };
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    /// `compare`, and the type of its answers.
    /// `Unit` at this level.
    /// A proof of `a ≤ b`, which holds.
    /// A record of this type, field by field.
    /// A search tree over ascending numerals.
    /// A term of `cx` that goes by the values of the subjects, each of which comes with its type.
    /// and is handed an induction hypothesis if there is one that takes no argument.
    /// From `no`, of an empty type, a term of `into`; all are of `cx`.
    /// The constructor at values for its fields, if it builds this type: those that the indices tell, else those that the hints give.
    /// The eliminator of `ty` at `on`, into a constant type. `method` gives the body for a constructor, under its fields and dimensions,
    /// The number, through a row of `suc`.
    /// the table has only to tell the rows apart
    /// ⊥ from `it`, a term of `cx` whose type `ty` is closed. Functions are taken at the values of `binders`, as far as these go.
    /// ⊥ from a line from `a` to `b` in `of`, a term under `cx` and a dimension.
    fn apart(&mut self, cx: Cx, along: Tm, [of, a, b]: [Val; 3], binders: &[V]) -> Option<Tm> {
    fn by_cases(
    fn by_halves(&mut self, cx: Cx, on: Tm, leaves: &[(Int, Tm)], end: End) -> Option<Tm> {
    fn compare(&mut self) -> (Tm, Val) {
    fn no_order(&mut self, a: Int, b: Int, it: Tm) -> Tm {
    pub fn absurd(&mut self, cx: Cx, (no, empty): (Tm, Val), into: Val) -> Option<Tm> {
    pub fn against(&mut self, cx: Cx, it: Tm, ty: Val, binders: &[V]) -> Option<Tm> {
    pub fn constructed(&mut self, ty: Val, c: ConId, hint: &dyn Fn(usize) -> Hint) -> Option<Tm> {
    pub fn fields(
    pub fn force(&mut self, v: Val) -> Val {
    pub fn mk(&mut self, node: Node) -> Tm {
    pub fn numeral(&mut self, mut v: Val) -> Option<Int> {
    pub fn order(&mut self, a: &Int, b: &Int) -> Option<Tm> {
    pub fn table(
    pub fn unit(&mut self, level: Level) -> Option<Tm> {
    pub level: Level,
    pub loose: bool,
    pub otherwise: Tm,
    pub ty: Tm,
    v.flags() & OPEN == 0
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Terms at closed types for check.rs, by computation: functions by tables, proofs of orders, and refutations.
/// Closed values for the subjects, and the closed term that they get.
/// Under more variables than this, a table only tells its rows apart.
/// What a table ends in: a closed type with its level, and the term for all that no row names.
const FAR: u32 = 200;
impl Trial<'_, '_, '_, '_> {
pub fn is_closed(v: Val) -> bool {
pub struct End {
pub type Row = (Vec<Val>, Tm);
use antt_values::cube::FIELDS;
use antt_values::value::OPEN;
use antt_values::{Binder, ConId, Cx, DataId, Level, Node, Scope, Tm, Val, View};
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::omega::write::{self, Exs};
use std::collections::BTreeMap;
use super::check::{Hint, Trial};
use super::proof::V;
use super::read::quoted;
use super::sums::added_up;
}
}
}
