// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When a call meets its expected type: before the first argument that needs it (s4 §4.5).

use crate::call::Infers;
use crate::fit::{At, Call};
use crate::{Cx, El};
use antt_tree::syntax::{ArgKind, LamBinder, List, Tm as Text, TmId};
use antt_values::cube::FIELDS;
use antt_values::{BitSet, Kind, Node, Open, Tm, Val, View};

/// Whether an argument asks for the expected type before it is checked.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Needs {
    No,
    /// it asks, and bars no later argument if the telescope cannot be gone through
    Early,
    Yes,
}

/// A text, the first free level there, and its type.
type Part = (u32, TmId, Val);

fn later(work: &mut Vec<Part>, it: Part) -> Needs {
    work.push(it);
    Needs::No
}

fn needs(it: bool) -> Needs {
    if it { Needs::Yes } else { Needs::No }
}

impl El<'_, '_> {
    /// How much the argument `e` at place `p` asks for the expected type.
    pub fn asks(&mut self, cx: Cx, c: &mut Call, p: usize, e: TmId) -> Needs {
        let dom = self.slot(c, p).dom;
        let lacks = self.lacks_a_place(c, p, dom);
        let entered = self.is_plain(dom) || matches!(self.m.node(dom), Node::Sub(..));
        if !lacks && self.nothing_open() || !entered {
            return Needs::No;
        }
        match self.tree[self.head_and_args(e).0] {
            _ if self.holds_a_call(e) => {}
            Text::Var(_) | Text::Proj(..) | Text::ProjN(..) | Text::Blank => return Needs::No,
            Text::Where(_) | Text::Sibling(_) | Text::Derived { .. } => return Needs::No,
            Text::Con(cons) if self.is_plain_con(cons) => return Needs::No,
            Text::Global(..) | Text::FromOutside(_) if !self.will_look_ahead(e) => {
                return Needs::No;
            }
            Text::Global(..) | Text::FromOutside(_) if lacks => return Needs::Early,
            _ => {}
        }
        self.with_unknowns(cx, c, p, |el, ty| el.needs_its_type(cx.depth(), e, ty))
    }

    /// Where a walk from this place on needs the value of an explicit argument, or meets a dimension or a face.
    pub fn stop_of_walk(&mut self, c: &mut Call, from: usize) -> Option<usize> {
        let (mut named, mut walked) = c
            .walked
            .take()
            .unwrap_or_else(|| (self.m.variables_below(c.cod, c.len), BitSet::NONE));
        let explicit = |el: &Self, p| {
            let slot = el.slot(c, p);
            !slot.by_name && matches!(slot.is, At::Text(_) | At::Blank(_) | At::Have(..))
        };
        for p in from..c.len {
            if !walked.has(p) && !explicit(self, p) {
                self.note_places([p, c.len], self.slot(c, p).dom, &mut named);
                walked.add(p);
            }
        }
        let stop = (from..c.len).find(|&p| {
            !self.is_a_term(self.slot(c, p).dom) || explicit(self, p) && named.has(c.index(p))
        });
        c.walked = Some((named, walked));
        stop
    }

    fn needs_its_type(&mut self, depth: u32, e: TmId, ty: Val) -> Needs {
        let (mut work, mut asks) = (vec![(depth, e, ty)], Needs::No);
        while let Some(next) = work.pop().filter(|_| asks < Needs::Yes) {
            asks = asks.max(self.needs_here(next, &mut work));
        }
        asks
    }

    /// What its own form asks; its parts go to `work`.
    fn needs_here(&mut self, (depth, e, ty): Part, work: &mut Vec<Part>) -> Needs {
        if self.m.open_in(ty) != Open::Terms {
            return Needs::No;
        }
        self.m.meter.walk(1);
        let ty = self.m.former(ty);
        let open = self.m.blocker(ty).is_some();
        match self.tree[e] {
            _ if let View::Sub(base, ..) = self.m.view(ty) => later(work, (depth, e, base)),
            _ if self.partial(ty).is_some() => Needs::No,
            Text::Let { body, .. } | Text::RecordUpdate(body, _) => later(work, (depth, body, ty)),
            Text::Lam(binders, body) => self.lambda_needs(binders, (depth, body, ty), work),
            Text::Tuple(_) | Text::RecordLit(_) if open => Needs::Yes,
            Text::Tuple(parts) => {
                let parts = Vec::from_iter(self.tree[parts].iter().map(|&part| Some(part)));
                self.parts_need(depth, &parts, (ty, FIELDS), work)
            }
            Text::RecordLit(fields) if self.m.record_fields(ty).is_some() => {
                let labels = self.m.terms.labels(self.m.labels(ty));
                let written = |&l| {
                    let found = self.tree[fields].iter().find(|f| self.name(f.0.name) == l);
                    found.map(|f| f.1)
                };
                let parts = Vec::from_iter(labels.iter().map(written));
                self.parts_need(depth, &parts, (ty, FIELDS), work)
            }
            Text::Hole { .. } | Text::End(_) | Text::Numeral(_) | Text::Text(_) => needs(open),
            Text::Elim { .. }
            | Text::Sys(_)
            | Text::Hcom { .. }
            | Text::Vin(_)
            | Text::Call(_)
            | Text::Unfold(..) => Needs::Yes,
            Text::Section(h, _) if let Text::Con(cons) = self.tree[h] => {
                needs(!self.is_plain_con(cons) && self.ends_open(depth, ty))
            }
            _ => match self.head_and_args(e) {
                (h, _) if matches!(self.tree[h], Text::Con(cons) if self.is_plain_con(cons)) => {
                    Needs::No
                }
                (h, args) if let Text::Con(cons) = self.tree[h] => {
                    match self.fields_written(cons, args, ty) {
                        Some((at, parts)) => self.parts_need(depth, &parts, (ty, at), work),
                        None => needs(self.ends_open(depth, ty)),
                    }
                }
                _ if self.will_look_ahead(e) || self.holds_a_call(e) => Needs::Early,
                _ => Needs::No,
            },
        }
    }

    fn ends_open(&mut self, mut depth: u32, mut ty: Val) -> bool {
        while let View::Pi(..) = self.m.view(ty) {
            let dom = self.m.pi_dom(ty);
            let x = self.m.fresh_variable(depth, dom).1;
            let cod = self.m.pi_cod(ty, x);
            (ty, depth) = (self.m.former(cod), depth + 1);
        }
        self.m.blocker(ty).is_some()
    }

    fn lambda_needs(
        &mut self,
        binders: List<LamBinder>,
        (mut depth, body, mut ty): Part,
        work: &mut Vec<Part>,
    ) -> Needs {
        let count = |b: &LamBinder| {
            if let LamBinder::Typed(xs, _) = b {
                xs.len()
            } else {
                1
            }
        };
        let each = |b| std::iter::repeat_n(b, count(b));
        let (mut all, mut asks) = (self.tree[binders].iter().flat_map(each), Needs::No);
        while let Some(binder) = all.next() {
            let next = match self.m.view(ty) {
                View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
                    let dom = self.m.pi_dom(ty);
                    let form = self.m.former(dom);
                    if self.m.blocker(form).is_some() {
                        match binder {
                            LamBinder::Pattern(..) => return Needs::Yes,
                            _ if self.m.kind(form) == Kind::Elim => asks = Needs::Early,
                            _ => {}
                        }
                    }
