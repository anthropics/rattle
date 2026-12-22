
















                            _ => {}
                            _ if self.m.kind(form) == Kind::Elim => asks = Needs::Early,
                            LamBinder::Pattern(..) => return Needs::Yes,
                            return headed(ty, under);
                            return true;
                        (ty, under) = (cod, under + 1);
                        1
                        if matches!(binder, LamBinder::Pattern(..)) && headed(dom, under) {
                        let Node::Pi(dom, cod) = terms.node(ty) else {
                        match binder {
                        None => needs(self.ends_open(depth, ty)),
                        open = open.less(&self.m.variables_among(dom, 0, &open));
                        return true;
                        Some((at, parts)) => self.parts_need(depth, &parts, (ty, at), work),
                        xs.len()
                        }
                        }
                        };
                    (1..n).for_each(|_| _ = all.next());
                    args.next();
                    args.next();
                    depth += 1;
                    depth += n;
                    for _ in 0..count {
                    found.map(|f| f.1)
                    if self.infers(a) == Infers::Yes {
                    if self.m.blocker(form).is_some() {
                    if self.name(label.label.name) == it.name =>
                    if self.needs_as_written(a, (dom, 0), &open) {
                    let count = if let LamBinder::Typed(xs, _) = binder {
                    let dims = self.m.new_dims(depth, ty);
                    let dom = self.m.pi_dom(ty);
                    let form = self.m.former(dom);
                    let found = self.tree[fields].iter().find(|f| self.name(f.0.name) == l);
                    let x = self.m.fresh_variable(depth, dom).1;
                    match self.fields_written(cons, args, ty) {
                    Needs::No
                    self.m.family(ty, dims)
                    self.m.pi_cod(ty, x)
                    self.needs_as_written(part, (field, under + k), open)
                    }
                    }
                    }
                    }
                    }
                    } else {
                    };
                !self.is_plain_con(cons) && ends_open()
                (h, _) if matches!(self.tree[h], Text::Con(cons) if self.is_plain_con(cons)) => {
                (h, args) if let Text::Con(cons) = self.tree[h] => {
                (None, Some(ArgKind::Explicit(a))) => {
                (self.tree[parts].iter().zip(fields).zip(0..)).any(|((&part, &field), k)| {
                (Some(_), _) => omitted = true,
                (Some(it), Some(ArgKind::Named(label, _)))
                (ty, under) = (cod, under + 1);
                1
                _ => Needs::No,
                _ => return asks.max(needs(self.m.blocker(ty).is_some())),
                _ => return false,
                _ => self.will_look_ahead(e),
                _ if self.will_look_ahead(e) || self.holds_a_call(e) => Needs::Early,
                _,
                _,
                for binder in &self.tree[binders] {
                let (mut ty, mut under) = (ty, under);
                let labels = self.m.terms.labels(self.m.labels(ty));
                let parts = Vec::from_iter(labels.iter().map(written));
                let parts = Vec::from_iter(self.tree[parts].iter().map(|&part| Some(part)));
                let written = |&l| {
                needs(!self.is_plain_con(cons) && self.ends_open(depth, ty))
                open.add(0);
                return Needs::No;
                self.needs_as_written(body, (ty, under), open)
                self.note_places([p, c.len], self.slot(c, p).dom, &mut named);
                self.parts_need(depth, &parts, (ty, FIELDS), work)
                self.parts_need(depth, &parts, (ty, FIELDS), work)
                Text::Con(cons) => !self.is_plain_con(cons) && ends_open(),
                Text::Elim { .. }
                Text::Tuple(_)
                View::Ext(n, ..) => {
                View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
                walked.add(p);
                xs.len()
                {
                | Text::Call(_)
                | Text::End(_)
                | Text::Hcom { .. }
                | Text::Hole { .. }
                | Text::Numeral(_)
                | Text::RecordLit(_)
                | Text::Sys(_)
                | Text::Text(_),
                | Text::Unfold(..),
                | Text::Vin(_)
                }
                }
                }
                }
                }
                }
                }
                })
                };
            !self.is_a_term(self.slot(c, p).dom) || explicit(self, p) && named.has(c.index(p))
            !slot.by_name && matches!(slot.is, At::Text(_) | At::Blank(_) | At::Have(..))
            (
            (
            (head.and_then(|x| x.checked_sub(under))).is_some_and(|x| open.has(x as usize))
            (Text::Lam(binders, body), _) => {
            (Text::Let { body, .. }, _) => self.needs_as_written(body, (ty, under), open),
            (Text::Section(h, _), _) if let Text::Con(cons) = self.tree[h] => {
            (Text::Tuple(parts), Node::RecTy(_, fields)) => {
            (ty, depth) = (self.m.former(cod), depth + 1);
            (ty, skeleton, open) = (cod, next, open.up(1));
            ) => headed(ty, under),
            ) => true,
            .take()
            .unwrap_or_else(|| (self.m.variables_below(c.cod, c.len), BitSet::NONE));
            .walked
            _ => match self.head_and_args(e) {
            _ => match self.tree[self.head_and_args(e).0] {
            _ => {}
            _ if let View::Sub(base, ..) = self.m.view(ty) => later(work, (depth, e, base)),
            _ if self.holds_a_call(e) => {}
            _ if self.partial(ty).is_some() => Needs::No,
            asks = asks.max(self.needs_here(next, &mut work));
            earlier.push(self.m.fresh_variable(depth + k as u32, entry).1);
            headed(ty, under)
            if !walked.has(p) && !explicit(self, p) {
            if let LamBinder::Typed(xs, _) = b {
            if omitted {
            let (mut ty, mut under) = (ty, under);
            let (place, next) = self.place(skeleton);
            let cod = self.m.pi_cod(ty, x);
            let dom = self.m.pi_dom(ty);
            let entry = self.m.entry_type(ty, which, k, |_, j| earlier[j]);
            let head = terms.var(terms.head_of(t));
            let mut omitted = false;
            let next = match self.m.view(ty) {
            let slot = el.slot(c, p);
            let x = self.m.fresh_variable(depth, dom).1;
            match (place, args.peek().map(|a| a.kind)) {
            return false;
            return false;
            return false;
            return known;
            return known;
            return Needs::No;
            return Needs::No;
            return Needs::No;
            Text::Con(cons) if self.is_plain_con(cons) => return Needs::No,
            Text::Elim { .. }
            Text::Global(..) | Text::FromOutside(_) if !self.will_look_ahead(e) => {
            Text::Global(..) | Text::FromOutside(_) if lacks => return Needs::Early,
            Text::Hole { .. } | Text::End(_) | Text::Numeral(_) | Text::Text(_) => needs(open),
            Text::Lam(binders, body) => self.lambda_needs(binders, (depth, body, ty), work),
            Text::Let { body, .. } | Text::RecordUpdate(body, _) => later(work, (depth, body, ty)),
            Text::RecordLit(fields) if self.m.record_fields(ty).is_some() => {
            Text::Section(h, _) if let Text::Con(cons) = self.tree[h] => {
            Text::Tuple(_) | Text::RecordLit(_) if open => Needs::Yes,
            Text::Tuple(parts) => {
            Text::Var(_) | Text::Proj(..) | Text::ProjN(..) | Text::Blank => return Needs::No,
            Text::Where(_) | Text::Sibling(_) | Text::Derived { .. } => return Needs::No,
            ty = self.m.former(next);
            while let Node::Pi(_, cod) = terms.node(ty) {
            work.extend(part.map(|part| (depth + len as u32, part, entry)));
            | Text::Call(_)
            | Text::Hcom { .. }
            | Text::Sys(_)
            | Text::Unfold(..) => Needs::Yes,
            | Text::Vin(_)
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
            } else {
            },
            },
            };
        &mut self,
        &mut self,
        (mut depth, body, mut ty): Part,
        (ty, which): (Val, u32),
        *self.calls.ahead[e.ix()].insert(found)
        *self.calls.holds_a_call[e.ix()].insert(found)
        // the omitted implicit arguments that nothing has settled, as indices
        args.next_if(|a| matches!(a.kind, ArgKind::Levels(_)));
        asks
        asks
        binders: List<LamBinder>,
        c.walked = Some((named, walked));
        depth: u32,
        false
        for (k, part) in parts.iter().enumerate().take(len) {
        for p in from..c.len {
        if !lacks && self.nothing_open() || !entered {
        if !self.m.names_among_from(ty, under, open, 0) {
        if let Some(known) = self.calls.ahead[e.ix()] {
        if let Some(known) = self.calls.holds_a_call[e.ix()] {
        if self.m.open_in(ty) != Open::Terms {
        if tree.calls() == 0 {
        if which == FIELDS && self.m.record_fields(ty).is_none() {
        let (h, args) = self.head_and_args(e);
        let (len, mut earlier, from) = (self.m.tele(ty, which).len(), Vec::new(), work.len());
        let (mut all, mut asks) = (self.tree[binders].iter().flat_map(each), Needs::No);
        let (mut named, mut walked) = c
        let (mut open, mut args) = (BitSet::NONE, self.tree[args].iter().peekable());
        let (mut work, mut asks) = (vec![(depth, e, ty)], Needs::No);
        let count = |b: &LamBinder| {
        let dom = self.slot(c, p).dom;
        let each = |b| std::iter::repeat_n(b, count(b));
        let ends_open = || {
        let entered = self.is_plain(dom) || matches!(self.m.node(dom), Node::Sub(..));
        let explicit = |el: &Self, p| {
        let found = self.looks_ahead_as_declared(e);
        let headed = |t, under| {
        let lacks = self.lacks_a_place(c, p, dom);
        let mut found = matches!(tree[e], Text::Call(_));
        let open = self.m.blocker(ty).is_some();
        let Some((mut ty, mut skeleton)) = self.declared_type(h) else {
        let stop = (from..c.len).find(|&p| {
        let terms = self.m.terms;
        let tree = self.tree;
        let ty = self.m.former(ty);
        match (self.tree[e], terms.node(ty)) {
        match self.tree[e] {
        match self.tree[self.head_and_args(e).0] {
        Needs::No
        parts: &[Option<TmId>],
        self.calls.ahead.resize(self.tree.tms(), None);
        self.calls.holds_a_call.resize(tree.tms(), None);
        self.m.blocker(ty).is_some()
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.walk(1);
        self.with_unknowns(cx, c, p, |el, ty| el.needs_its_type(cx.depth(), e, ty))
        stop
        tree.kids(e, |k| found = found || self.holds_a_call(k));
        while let Node::Pi(dom, cod) = self.m.node(ty) {
        while let Some(binder) = all.next() {
        while let Some(next) = work.pop().filter(|_| asks < Needs::Yes) {
        while let View::Pi(..) = self.m.view(ty) {
        work.push((depth, body, ty));
        work: &mut Vec<Part>,
        work: &mut Vec<Part>,
        work[from..].reverse();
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
        }
        });
        };
        };
        };
        };
        };
    ) -> Needs {
    ) -> Needs {
    /// How much the argument `e` at place `p` asks for the expected type.
    /// it asks, and bars no later argument if the telescope cannot be gone through
    /// The type stands under so many binders more than `open` counts.
    /// The written parts at the entries of a telescope of the type, the earlier entries being variables.
    /// What its own form asks; its parts go to `work`.
    /// Where a walk from this place on needs the value of an explicit argument, or meets a dimension or a face.
    /// Whether a tactic is called in the text.
    /// Whether the application meets its expected type before its arguments, by the text and the declared type of its head.
    Early,
    fn ends_open(&mut self, mut depth: u32, mut ty: Val) -> bool {
    fn lambda_needs(
    fn looks_ahead_as_declared(&mut self, e: TmId) -> bool {
    fn needs_as_written(&mut self, e: TmId, (ty, under): (Tm, u32), open: &BitSet) -> bool {
    fn needs_here(&mut self, (depth, e, ty): Part, work: &mut Vec<Part>) -> Needs {
    fn needs_its_type(&mut self, depth: u32, e: TmId, ty: Val) -> Needs {
    fn parts_need(
    fn will_look_ahead(&mut self, e: TmId) -> bool {
    if it { Needs::Yes } else { Needs::No }
    Needs::No
    No,
    pub fn asks(&mut self, cx: Cx, c: &mut Call, p: usize, e: TmId) -> Needs {
    pub fn holds_a_call(&mut self, e: TmId) -> bool {
    pub fn stop_of_walk(&mut self, c: &mut Call, from: usize) -> Option<usize> {
    work.push(it);
    Yes,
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! When a call meets its expected type: before the first argument that needs it (s4 §4.5).
/// A text, the first free level there, and its type.
/// Whether an argument asks for the expected type before it is checked.
fn later(work: &mut Vec<Part>, it: Part) -> Needs {
fn needs(it: bool) -> Needs {
impl El<'_, '_> {
pub enum Needs {
type Part = (u32, TmId, Val);
use antt_tree::syntax::{ArgKind, LamBinder, List, Tm as Text, TmId};
use antt_values::cube::FIELDS;
use antt_values::{BitSet, Kind, Node, Open, Tm, Val, View};
use crate::call::Infers;
use crate::fit::{At, Call};
use crate::{Cx, El};
}
}
}
}
