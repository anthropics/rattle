// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hovers and fillings.

use super::{Teller, span, termmap};
use crate::ast::{self, Tm as A};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{At, Blank, Filled, Gather, InfoKind};
use crate::hash::{Map, Set};
use crate::token::TokIx;
use antt_terms::syntax::{Ix, RecordId, Tm};
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::made::{Hover, Hovered, Shows};
use antt_tree::syntax::{self as s, DeclId, DeclKind, Origin, TmId, Var};
use antt_tree::{Place, Tree};

/// The binders that an editor shows by their types: the others it shows by what is written at them.
fn shown_by_their_types(tree: &Tree) -> Set<Var> {
    let (mut all, mut pats) = (Set::default(), Vec::new());
    let arg = |it: &s::ArgPat| match *it {
        s::ArgPat::Explicit(p) | s::ArgPat::Named(_, p) => Some(p),
        s::ArgPat::PassedOver { .. } => None,
    };
    for e in (0..tree.tms()).map(TmId::new) {
        match tree[e] {
            s::Tm::Lam(binders, _) => (tree[binders].iter()).for_each(|b| match *b {
                s::LamBinder::Var(x) | s::LamBinder::Implicit(_, x) => _ = all.insert(x),
                s::LamBinder::Typed(..) => {}
                s::LamBinder::Pattern(p, _) => pats.push(p),
            }),
            s::Tm::Let { pat, ty, .. } if ty.is_none() || !matches!(tree[pat], s::Pat::Var(_)) => {
                pats.push(pat)
            }
            s::Tm::Elim { cases, .. } => pats.extend(tree[cases].iter().map(|it| it.pat)),
            _ => {}
        }
    }
    for d in (0..tree.decls()).map(DeclId::new) {
        if let DeclKind::Function { clauses, .. } = tree[d].kind {
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            pats.extend(lists.flat_map(|it| &tree[it]).filter_map(arg));
        }
    }
    while let Some(p) = pats.pop() {
        match tree[p] {
            s::Pat::Var(x) => _ = all.insert(x),
            s::Pat::Blank => {}
            s::Pat::Hyp(x, h) => all.extend([x, h]),
            s::Pat::Tuple(parts) => pats.extend(&tree[parts]),
            s::Pat::Record { parts, .. } => pats.extend(tree[parts].iter().map(|it| it.1)),
            s::Pat::Con(_, args) => pats.extend(tree[args].iter().filter_map(arg)),
        }
    }
    all
}

impl Teller<'_, '_, '_, '_> {
    pub(super) fn node_of(&mut self, e: TmId) -> ast::TmRef {
        let (arena, node) = self.back.nodes[e.ix()];
        self.el.in_arena(self.arena(arena));
        node
    }

    fn token(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Option<TokIx> {
        match at {
            Hovered::Binder(x) => Some(self.tok(x)),
            Hovered::Token(at) => by_place.get(&at).copied(),
            Hovered::LabelOf(e) => {
                let node = self.node_of(e);
                match self.el.ast.get(node) {
                    A::Proj(_, label) => Some(*label),
                    A::ProjN(_, _, label) => label.0,
                    A::OpApp { op: head, .. } | A::Head(head) => match head {
                        ast::Head::ProjOf { field, .. } => Some(*field),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn places(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Vec<At> {
        match at {
            Hovered::Node(e) => {
                let node = self.node_of(e);
                vec![self.el.whole(node)]
            }
            Hovered::Head(e) => {
                let node = self.node_of(e);
                match self.el.ast.get(node) {
                    A::OpApp { parts, .. } if !parts.is_empty() => {
                        parts.iter().map(|it| self.el.head_of(node, *it)).collect()
                    }
                    A::Tactic { name_at, .. } => vec![self.el.head_of(node, *name_at)],
                    _ => vec![self.el.head_of(node, span(self.tree.at(e)))],
                }
            }
            Hovered::Formula(at) => vec![At::place(span(at))],
            _ => Vec::from_iter(self.token(at, by_place).map(|it| self.el.name_at(it))),
        }
    }

    /// It was too long to read.
    fn is_left_out(&self, it: Shown) -> bool {
        self.made.told.shown[it.0 as usize].0 == u32::MAX
    }

    /// The editor's second run tells where projections lead, and no more.
    fn records_no_types(&self) -> bool {
        self.el.record_projections && !self.el.record_info
    }

    pub(super) fn hovers(&mut self) {
        if self.made.hovers.is_empty() {
            return;
        }
        let (tree, typed) = (self.tree, shown_by_their_types(self.tree));
        let state = self.el.signature_state;
        let fields = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
            DeclKind::Record { fields, .. } => &tree[fields],
            _ => &[],
        });
        let its_label =
            |it: &&s::Field| it.label.at == tree[it.var].at && it.label.name == tree[it.var].name;
        let labels: Set<Var> = fields.filter(its_label).map(|it| it.var).collect();
        let is_data = |d| matches!(self.tree[DeclId::new(d)].kind, DeclKind::Data { .. });
        let data = (0..self.tree.decls()).any(is_data);
        let placed = |&t: &TokIx| (crate::trees::lower::place(self.el.toks.span(t)), t);
        let by_place = Map::from_iter(self.back.labels.iter().map(placed));
        let key = |it: &Hover| {
            let context = it
                .shown()
                .next()
                .map(|it| self.made.told.shown[it.0 as usize].1);
            let which = match it.is {
                Shows::Account(number) => (number, 0),
                Shows::Field { record, k, .. } => (record, k),
                _ => (0, 0),
            };
            (
                it.at,
                std::mem::discriminant(&it.is),
                it.copy,
                context,
                which,
            )
        };
        // (`(← m)` becomes a `>>=` call and a λ at its own place: their types are left out, so that the place shows what `m` gave)
        let an_action = |e| match tree[TmId::new(e)] {
            s::Tm::Lam(binders, _) if let [s::LamBinder::Var(x)] = tree[binders] => {
                (self.el.toks.generated(self.tok(x)))
                    .is_some_and(|it| crate::scope::nested_action_of(&it.1.by).is_some())
            }
            _ => false,
        };
        let actions = (0..tree.tms()).filter(|e| !self.el.for_a_print() && an_action(*e));
        let actions: Set<Place> = actions.map(|e| tree.at(TmId::new(e))).collect();
        let binds = |it: &Hover| matches!(it.at, Hovered::Node(e) if matches!(tree[e], s::Tm::App(..) | s::Tm::Lam(..)) && actions.contains(&tree.at(e)));
        let last: Map<_, usize> = Map::from_iter(self.made.hovers.iter().map(key).zip(0..));
        let all = !self.records_no_types();
        let counts = |&(k, it): &(usize, &Hover)| {
            last[&key(it)] == k && (all || matches!(it.is, Shows::Field { .. })) && !binds(it)
        };
        for (_, it) in Vec::from_iter(self.made.hovers.iter().enumerate().filter(counts)) {
            (self.lacks, self.el.amb.in_the_copy) = (false, it.copy);
            self.arrive_at(match it.at {
                Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
                Hovered::Binder(x) => self.tree[x].at,
                Hovered::Token(at) | Hovered::Formula(at) => at,
            });
            if let (Shows::Goal(ty), Hovered::Node(e)) = (&it.is, it.at) {
                let (node, cx, ty) = (self.node_of(e), self.cx(*ty), self.val(*ty));
                let ty = self.st.through_solutions(ty).v;
                self.el.note_the_goal(&cx, self.st, node, &ty);
                continue;
            }
            // (an editor shows a binder by what is written at it, and a field by its declaration)
            if let Hovered::Binder(x) = it.at {
                let blank = self.tree[x].origin == Origin::Blank;
                let shown = typed.contains(&x) || blank || self.el.for_a_print();
                if !shown || labels.contains(&x) {
                    continue;
                }
            }
            let ats = self.places(it.at, &by_place);
            let words = match it.is {
                Shows::Account(number) => {
                    if let Some((words, run)) = self.account(number) {
                        self.el.note_words(ats[0], &words, Some(run));
                    }
                    continue;
                }
                Shows::Sortless(Sortless::Pretype) => "(a pretype)",
                Shows::Sortless(Sortless::Interval) => "(the interval: a sort, in no universe)",
                Shows::Sortless(Sortless::Cofibrations) => {
                    "(the cofibrations: a sort, in no universe)"
                }
                Shows::Sortless(Sortless::Proofs) => {
                    "(a cofibration's proofs: a sort, in no universe)"
                }
                Shows::Dimension => "𝕀",
                Shows::Cofibration => "𝔽",
                Shows::Field { record, k, given } => {
                    let (record, k) = (RecordId(record), k as usize);
                    match self.token(it.at, &by_place) {
                        Some(label) if given => self.el.note_label(label, record, k),
                        Some(label) => self.el.note_projection(label, record, k),
                        None => {}
                    }
