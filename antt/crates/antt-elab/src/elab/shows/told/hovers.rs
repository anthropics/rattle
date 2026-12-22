









                                .for_each(|at| self.el.note_a_type_not_shown(at, kind, run))
                            && ts.get(x) == ts.get(y)
                            &cx,
                            (ats.into_iter())
                            (f.lifted.spine.apply(ts, head, depth + more + under), node);
                            (own, node) = (f, g);
                            (self.el).note_the_arrows(&cx, self.st, ats, &pieces, kind, cx.lvl().0)
                            0,
                            ats[0],
                            InfoKind::Name,
                            let run = self.el.run_in(&cx, self.st);
                            self.st,
                            Val::NONE,
                        ),
                        // (a recursive field has no type yet)
                        _ => InfoKind::HeadAtItsUse,
                        _ => None,
                        ast::Head::ProjOf { field, .. } => Some(*field),
                        false => self.el.note_binder(&cx, self.st, tok),
                        false => {
                        let (mut own, mut node) =
                        let head = ts.add(Tm::Meta(f.lifted.meta));
                        let v = cx.k.eval(self.st, t);
                        None => {}
                        own == head && ts.get(node) == ts.get(head)
                        parts.iter().map(|it| self.el.head_of(node, *it)).collect()
                        self.el.note_term(&cx, self.st, ats[0], (t, ty));
                        self.el.note_words(ats[0], &words, Some(run));
                        self.el.shown_val(cx, self.st, &v, false).0
                        Shows::Checked(_) => InfoKind::Checked,
                        Shows::Name(_) => InfoKind::Name,
                        Shows::Synthesized(_) => InfoKind::Synthesized,
                        Some(label) => self.el.note_projection(label, record, k),
                        Some(label) if given => self.el.note_label(label, record, k),
                        true => (self.el).note_node_below(
                        true => {
                        unreachable!("a binder")
                        while let (Tm::App(f, x), Tm::App(g, y)) = (ts.get(own), ts.get(node))
                        {
                        }
                        }
                        }
                    "(a cofibration's proofs: a sort, in no universe)"
                    "(the cofibrations: a sort, in no universe)"
                    *name = cx.written_by_a_definition(self.st, *l);
                    .is_some_and(|it| crate::scope::nested_action_of(&it.1.by).is_some())
                    _ => None,
                    _ => ts.name_str(entry.name).to_string(),
                    _ => vec![self.el.head_of(node, span(self.tree.at(e)))],
                    A::OpApp { op: head, .. } | A::Head(head) => match head {
                    A::OpApp { parts, .. } if !parts.is_empty() => {
                    A::Proj(_, label) => Some(*label),
                    A::ProjN(_, _, label) => label.0,
                    A::Tactic { name_at, .. } => vec![self.el.head_of(node, *name_at)],
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    false => cx.show_term_within(self.st, self.el, t, depth, Some(cap)),
                    if !(self.lacks || it.shown().any(|it| self.is_left_out(it))) {
                    if let Some((words, run)) = self.account(number) {
                    let (cx, Hovered::Binder(x)) = (self.cx(at), it.at) else {
                    let (cx, t) = (self.cx(t), self.tm(t));
                    let (record, k) = (RecordId(record), k as usize);
                    let cx = self.cx(it.shown().next().expect("a type"));
                    let is = |f: &std::rc::Rc<crate::elab::shows::lift::WhereFn>| {
                    let k = over.binary_search(&level).ok()?;
                    let k = wheres.iter().position(is)? as u32;
                    let kind = match it.is {
                    let level = termmap::level_if_free(depth + more, under, i)?;
                    let pieces = Vec::from_iter(it.shown().map(|it| self.val(it)));
                    let tok = self.tok(x);
                    let ty = ty.map_or(Val::NONE, |ty| self.val(ty));
                    match data && cx.slot(self.el.binder_id(tok)).is_none() {
                    match self.lacks || it.shown().any(|it| self.is_left_out(it)) {
                    match self.token(it.at, &by_place) {
                    self.lacks = false;
                    Some(ts.add(Tm::Var(Ix((over.len() - 1 - k) as u32 + under))))
                    Some(ts.add(Tm::Var(Ix(more - 1 - k + under))))
                    true => {
                    Val::STAR => "*".to_string(),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    },
                    };
                    };
                    };
                &mut |_, under, node| {
                (self.beginnings.get(&it.at).copied()).or(whole.map(|k| TmId::new(*k)))
                (self.el.toks.generated(self.tok(x)))
                .for_each(|at| self.el.note_words(at, words, None));
                .map(|it| self.made.told.shown[it.0 as usize].1);
                .next()
                .shown()
                // (through the `where` functions)
                _ => (0, 0),
                _ => (Blank::Underscore, Thing::None, Thing::None),
                _ => (declared(self, head), self.binder(binder)),
                _ => None,
                _ => t.back.nodes[e.ix()],
                _ => {
                at_a_limit: it.read && self.lacks,
                binder,
                blank,
                Blank::Underscore => Default::default(),
                BlankOrigin::Field { con, field } => (Blank::Field, con, field),
                BlankOrigin::Implicit { head, binder, .. } => (Blank::Implicit, head, binder),
                blocks: self.el.modules.clone(),
                bound_as,
                by_lines,
                context,
                continue;
                continue;
                cx.writable_at_levels(ts, &Vec::from_iter(over.iter().map(|l| Some(*l))));
                false,
                for (name, l) in names.iter_mut().zip(&over).filter(|it| it.0.is_none()) {
                head: row,
                Hovered::Binder(x) => self.tree[x].at,
                Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
                Hovered::Token(at) | Hovered::Formula(at) => at,
                if !shown || labels.contains(&x) {
                it.at,
                it.copy,
                let (node, cx, ty) = (self.node_of(e), self.cx(*ty), self.val(*ty));
                let blank = self.tree[x].origin == Origin::Blank;
                let entry = cx.k.lookup(self.st, depth - 1 - level).expect("an entry");
                let node = self.node_of(e);
                let node = self.node_of(e);
                let node = self.node_of(e);
                let shown = match self.el.metas.holds_any_metavariable(ts, t) {
                let shown = typed.contains(&x) || blank || self.el.for_a_print();
                let ty = self.st.through_solutions(ty).v;
                let whole = self.placed.get(&(site.start, site.end));
                level_names: self.el.metas.level_names(&self.el.level_names),
                match cx.k.value(self.st, depth - 1 - level) {
                match self.el.ast.get(node) {
                match self.el.ast.get(node) {
                named: head,
                named_so,
                node.filter(|_| antt_text::names::bare(&of) == crate::scope::PARAMETERS)
                of = self.el.name_in_the_text(node).unwrap_or(of);
                of,
                pats.push(pat)
                s::LamBinder::Pattern(p, _) => pats.push(p),
                s::LamBinder::Typed(..) => {}
                s::LamBinder::Var(x) | s::LamBinder::Implicit(_, x) => _ = all.insert(x),
                s::Tm::App(h, _) | s::Tm::Section(h, _) => t.back.nodes[h.ix()],
                self.el.note_the_goal(&cx, self.st, node, &ty);
                self.st,
                shown,
                shown.print().into_text()
                Shows::Account(number) => (number, 0),
                Shows::Account(number) => {
                Shows::Bound(at) => {
                Shows::Cofibration => "𝔽",
                Shows::Dimension => "𝕀",
                Shows::Field { record, k, .. } => (record, k),
                Shows::Field { record, k, given } => {
                Shows::Sortless(Sortless::Cofibrations) => {
                Shows::Sortless(Sortless::Interval) => "(the interval: a sort, in no universe)",
                Shows::Sortless(Sortless::Pretype) => "(a pretype)",
                Shows::Sortless(Sortless::Proofs) => {
                Shows::Term(t, ty) => {
                site,
                solution,
                Some((f.name.clone(), self.el.toks.span(f.at).start))
                std::mem::discriminant(&it.is),
                termmap::map_vars_of_a_graph(ts, self.st, named_so, &mut |_, under, i| {
                Thing::Item(g) | Thing::Field(g, _) => Some(ast::GlobalId(g.0)),
                ts,
                vec![self.el.whole(node)]
                Vec::from_iter(names.into_iter().map(named).chain(wheres.iter().map(own)));
                w.and_then(|(n, id)| Some((ts.name_str(n).to_string(), id.place()?)))
                which,
                written,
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
                },
                };
            (
            (self.lacks, self.el.amb.in_the_copy) = (false, it.copy);
            )
            );
            .filter(|_| !self.made.filled.is_empty());
            .map(TmId::new)
            // (an editor shows a binder by what is written at it, and a field by its declaration)
            // (it stands over the variables, the `let`s that it names, and the `where` functions)
            // (what a recursive call writes at an argument that the clauses match on goes into the term by its value)
            _ => &[],
            _ => false,
            _ => None,
            _ => t.declared_as(it),
            _ => Vec::from_iter(self.token(at, by_place).map(|it| self.el.name_at(it))),
            _ => {}
            ats.into_iter()
            crate::elab::derived::free_levels(ts, named_so, depth + more, &mut |l| over.push(l));
            DeclKind::Record { fields, .. } => &tree[fields],
            Hovered::Binder(x) => Some(self.tok(x)),
            Hovered::Formula(at) => vec![At::place(span(at))],
            Hovered::Head(e) => {
            Hovered::LabelOf(e) => {
            Hovered::Node(e) => {
            Hovered::Token(at) => by_place.get(&at).copied(),
            if !seen.insert((blank, site, binder.clone())) {
            if calls.iter().any(|call| call.covers(site)) {
            if let (Shows::Goal(ty), Hovered::Node(e)) = (&it.is, it.at) {
            if let Hovered::Binder(x) = it.at {
            if let Some(node) =
            it => matches!(it, s::Tm::Sibling(_)),
            last[&key(it)] == k && (all || matches!(it.is, Shows::Field { .. })) && !binds(it)
            let (blank, head, binder) = match it.origin {
            let (here, t) = (self.place_of(it.term).0, self.tm(it.term));
            let (mut of, binder) = match blank {
            let (ts, cx, depth) = (self.el.terms(), &here.cx, here.cx.lvl().0);
            let ats = self.places(it.at, &by_place);
            let bound_as = Vec::from_iter(over.iter().map(bound_as));
            let bound_as = |level: &u32| {
            let by_lines = solution.map_or(Vec::new(), |t| self.el.seen.names_by_lines(&place, t));
            let cap = crate::fillings::LONGEST;
            let context = it
            let head = node.and_then(|it| self.el.head_named_at(self.arena(it.0), it.1));
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            let more = wheres.len() as u32;
            let mut names =
            let mut over = Vec::from_iter(here.variables.iter().copied().filter(|_| read));
            let named = |t: &Self, e: TmId| match t.tree[e] {
            let named = |w: Option<(_, ast::BinderId)>| {
            let named_so = termmap::map_nodes_of_a_graph(
            let named_so = termmap::shift_a_graph(ts, self.st, t, more);
            let node = (it.of.or_else(there).filter(|_| omits)).map(|e| named(self, e));
            let omits = blank != Blank::Underscore;
            let open = |t| self.el.metas.undetermined_in(ts, t, true).is_some();
            let own = |f: &std::rc::Rc<crate::elab::shows::lift::WhereFn>| {
            let place = self.el.place();
            let read = it.read && !self.lacks && !open(t);
            let row = match head {
            let shown = read.then(|| {
            let site = span(it.at);
            let solution = read.then(|| {
            let there = || {
            let wheres = (self.el).wheres_in_view(depth, &cx.reach().bound_with_no_entry());
            let which = match it.is {
            let words = match it.is {
            let written =
            over.dedup();
            over.extend(depth..depth + more);
            over.retain(|l| *l < depth);
            over.sort();
            pats.extend(lists.flat_map(|it| &tree[it]).filter_map(arg));
            return;
            s::Pat::Blank => {}
            s::Pat::Con(_, args) => pats.extend(tree[args].iter().filter_map(arg)),
            s::Pat::Hyp(x, h) => all.extend([x, h]),
            s::Pat::Record { parts, .. } => pats.extend(tree[parts].iter().map(|it| it.1)),
            s::Pat::Tuple(parts) => pats.extend(&tree[parts]),
            s::Pat::Var(x) => _ = all.insert(x),
            s::Tm::App(h, _) => matches!(tree[h], s::Tm::Sibling(_)),
            s::Tm::Elim { cases, .. } => pats.extend(tree[cases].iter().map(|it| it.pat)),
            s::Tm::Lam(binders, _) => (tree[binders].iter()).for_each(|b| match *b {
            s::Tm::Lam(binders, _) if let [s::LamBinder::Var(x)] = tree[binders] => {
            s::Tm::Let { pat, ty, .. } if ty.is_none() || !matches!(tree[pat], s::Pat::Var(_)) => {
            self.arrive_at(it.at);
            self.arrive_at(match it.at {
            self.el.filled.push(Filled {
            self.el.gathers = Gather::Names;
            self.lacks = false;
            self.lacks |= self.is_left_out(it.term);
            Thing::Item(g) | Thing::Field(g, _) => t.el.seen.row(ast::GlobalId(g.0)).name.into(),
            {
            |it: &&s::Field| it.label.at == tree[it.var].at && it.label.name == tree[it.var].name;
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
            }),
            });
            });
            });
            });
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
        (self.el.amb.in_the_copy, self.el.signature_state) = (0, state);
        // (`(← m)` becomes a `>>=` call and a λ at its own place: their types are left out, so that the place shows what `m` gave)
        for (_, it) in Vec::from_iter(self.made.hovers.iter().enumerate().filter(counts)) {
        for it in self.made.filled.iter().filter(|_| all) {
        if let DeclKind::Function { clauses, .. } = tree[d].kind {
        if let Gather::Fillings(_) = self.el.gathers {
        if self.made.hovers.is_empty() {
        let (arena, node) = self.back.nodes[e.ix()];
        let (tree, mut seen): (_, Set<_>) = (self.tree, Set::default());
        let (tree, typed) = (self.tree, shown_by_their_types(self.tree));
        let actions = (0..tree.tms()).filter(|e| !self.el.for_a_print() && an_action(*e));
        let actions: Set<Place> = actions.map(|e| tree.at(TmId::new(e))).collect();
        let all = !self.records_no_types();
        let all = !self.records_no_types();
        let all = (0..tree.tms())
        let an_action = |e| match tree[TmId::new(e)] {
        let binds = |it: &Hover| matches!(it.at, Hovered::Node(e) if matches!(tree[e], s::Tm::App(..) | s::Tm::Lam(..)) && actions.contains(&tree.at(e)));
        let by_place = Map::from_iter(self.back.labels.iter().map(placed));
        let calls = Vec::from_iter(all.filter(recursive).map(|e| span(tree.at(e))));
        let counts = |&(k, it): &(usize, &Hover)| {
        let data = (0..self.tree.decls()).any(is_data);
        let declared = |t: &Self, it| match it {
        let fields = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
        let is_data = |d| matches!(self.tree[DeclId::new(d)].kind, DeclKind::Data { .. });
        let its_label =
        let key = |it: &Hover| {
        let labels: Set<Var> = fields.filter(its_label).map(|it| it.var).collect();
        let last: Map<_, usize> = Map::from_iter(self.made.hovers.iter().map(key).zip(0..));
        let placed = |&t: &TokIx| (crate::trees::lower::place(self.el.toks.span(t)), t);
        let recursive = |e: &TmId| match tree[*e] {
        let state = self.el.signature_state;
        match at {
        match at {
        match tree[e] {
        match tree[p] {
        node
        s::ArgPat::Explicit(p) | s::ArgPat::Named(_, p) => Some(p),
        s::ArgPat::PassedOver { .. } => None,
        self.el.in_arena(self.arena(arena));
        self.el.record_projections && !self.el.record_info
        self.made.told.shown[it.0 as usize].0 == u32::MAX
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
    /// It was too long to read.
    /// The editor's second run tells where projections lead, and no more.
    all
    fn is_left_out(&self, it: Shown) -> bool {
    fn places(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Vec<At> {
    fn records_no_types(&self) -> bool {
    fn token(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Option<TokIx> {
    for d in (0..tree.decls()).map(DeclId::new) {
    for e in (0..tree.tms()).map(TmId::new) {
    let (mut all, mut pats) = (Set::default(), Vec::new());
    let arg = |it: &s::ArgPat| match *it {
    pub(super) fn fillings(&mut self) {
    pub(super) fn hovers(&mut self) {
    pub(super) fn node_of(&mut self, e: TmId) -> ast::TmRef {
    while let Some(p) = pats.pop() {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Hovers and fillings.
/// The binders that an editor shows by their types: the others it shows by what is written at them.
fn shown_by_their_types(tree: &Tree) -> Set<Var> {
impl Teller<'_, '_, '_, '_> {
use antt_terms::syntax::{Ix, RecordId, Tm};
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::made::{Hover, Hovered, Shows};
use antt_tree::syntax::{self as s, DeclId, DeclKind, Origin, TmId, Var};
use antt_tree::{Place, Tree};
use crate::ast::{self, Tm as A};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{At, Blank, Filled, Gather, InfoKind};
use crate::hash::{Map, Set};
use crate::token::TokIx;
use super::{Teller, span, termmap};
}
}
