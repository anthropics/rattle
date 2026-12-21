// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks' parameters, `mutual` functions and `open` lines (s4 §4.12).

use crate::decl::{Places, Stated};
use crate::text::Rule;
use crate::wait::Mark;
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
use antt_tree::finding::parts::{ClosedByAConstructor, FieldNamedBy, Sortless};
use antt_tree::finding::{
    CannotInfer, DependsOnUnadmitted, ExpectedRecord, ExpectedType, Mark as Told, Matter,
    NotASignature, NotYetSupported, Scope, Thing, TypeMismatch,
};
use antt_tree::made::{Ask, Made, Opened, Role, Signature};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::{
    ArgKind, ArgPat, BinderKind, DeclId, DeclKind, List, Opened as Listed, Pat, PatHead,
    Tm as Text, TmId, Var,
};
use antt_tree::{Finding, Place};
use antt_values::hash::Map;
use antt_values::{Binder, Labels, Lenv, Name, Node, Open, Tag, Tm, Val, View};

/// The parameters of the blocks around the group.
pub struct Shared {
    pub cx: Cx,
    /// each with its type, under those before it
    pub binders: Vec<(Var, Tm)>,
    /// where each type was read
    pub read_in: Vec<Cx>,
    pub places: Places,
    /// the first that lies in no universe, with the place of its type
    pub sortless: Option<(usize, Place, Sortless)>,
    /// the first whose type the headers leave open, with the place of its type
    pub open: Option<(usize, Place)>,
}

impl Shared {
    pub fn len(&self) -> usize {
        self.binders.len()
    }
}

impl El<'_, '_> {
    /// The blocks' parameters, which each group reads (s4 §4.12).
    pub fn shared(&mut self) -> Res<Shared> {
        let mut it = Shared {
            cx: self.empty_cx(),
            binders: Vec::new(),
            read_in: Vec::new(),
            places: Places::default(),
            sortless: None,
            open: None,
        };
        let mut types_at = Vec::new();
        let first = match self.tree[self.tree.root()].kind {
            DeclKind::Mutual(members) if !members.is_empty() => {
                self.tree[self.tree[members][0]].kind
            }
            kind => kind,
        };
        let of_a_type = matches!(first, DeclKind::Data { .. } | DeclKind::Record { .. });
        for (block, k) in self.tree[self.tree.blocks].iter().zip(1..) {
            self.add_places(block.params, &mut it.places);
            for b in &self.tree[block.params] {
                let at = self.tree.at(b.ty);
                let proof = |written_so| match of_a_type {
                    true => {
                        let (parameter, parameter_is, ty) = (None, Sortless::Proofs, None);
                        Err(ExpectedType::ParameterOfABlockInNoUniverse {
                            parameter,
                            parameter_is,
                            ty,
                        }
                        .at(at))
                    }
                    false => {
                        Err(NotYetSupported::CofibrationParameterOfABlock { written_so }.at(at))
                    }
                };
                if b.kind == BinderKind::Cof {
                    return proof(true);
                }
                if b.vars.is_empty() {
                    return Err(TypeMismatch::ParameterOfABlockWithoutAName.at(at));
                }
                let mut known = None;
                for &x in &self.tree[b.vars] {
                    let header = self.mark_cx(it.cx, Told::Header(k - 1));
                    let header =
                        self.with_ambient(header, |it| (it.declared_type, it.header) = (true, k));
                    let (ty, sort) = self.type_of_group(header, b.ty, &mut known)?;
                    if sort == Sort::Proof {
                        return proof(false);
                    }
                    it.sortless = it
                        .sortless
                        .or(sort.kan().err().map(|s| (it.binders.len(), at, s)));
                    it.read_in.push(it.cx);
                    types_at.push(at);
                    it.cx = self.bind(it.cx, Called::Var(x), ty.val).0;
                    let (known, open) = (it.binders.len(), self.m.open_in_term(ty.tm));
                    self.calls.heads.of_no_known_type.truncate(known);
                    self.calls.heads.of_no_known_type.push(open == Open::Terms);
                    it.binders.push((x, ty.tm));
                }
            }
            self.calls.heads.left_open |= !self.nothing_open();
        }
        let open = (it.binders.iter()).position(|b| self.m.first_in_term(b.1).is_some());
        it.open = open.map(|k| (k, types_at[k]));
        Ok(it)
    }

    pub fn pi_shared(&mut self, shared: &Shared, t: Tm) -> Tm {
        shared.binders.iter().rev().fold(t, |t, &(x, a)| {
            let x = self.name(self.tree[x].name);
            self.m.out().pi(x, a, t)
        })
    }

    /// The binder that a Π's domain asks of a λ.
    pub fn binder_for(&self, dom: Tm) -> Binder {
        match self.m.node(dom) {
            Node::Interval => Binder::Dim,
            Node::CofSort => Binder::Cof,
            Node::PrfSort(phi) => Binder::Proof(phi),
            _ => Binder::Term,
        }
    }

    pub fn lam_shared(&mut self, shared: &Shared, t: Tm) -> Tm {
        shared.binders.iter().rev().fold(t, |t, &(x, a)| {
            let (x, binder) = (self.name(self.tree[x].name), self.binder_for(a));
            self.m.out().lam(x, binder, t)
        })
    }

    /// A closed term at the blocks' variables, in their context.
    pub fn at_shared(&mut self, shared: &Shared, f: Tm) -> Tm {
        let all = Vec::from_iter((0..shared.len() as u32).rev().map(|x| self.m.out().var(x)));
        self.m.out().app(f, &all)
    }

    /// The first `n` binders of a closed type or term, and what stands beneath them.
    pub fn beneath(&self, mut t: Tm, n: usize) -> (Vec<Tm>, Tm) {
        let mut all = Vec::new();
        for _ in 0..n {
            if let Node::Moved(inner, []) = self.m.node(t) {
                t = inner;
            }
            all.push(t);
            t = *self.m.terms.children(t).last().expect("a binder");
        }
        (all, t)
    }

    /// Where bodies are read: under the symbols of `top`, with the blocks' parameters at the types that the closed type `ty` gives them.
    pub fn under_guard(&mut self, shared: &Shared, top: Cx, ty: Tm) -> Cx {
        if self.symbols(top).is_empty() && shared.binders.iter().all(|it| !self.m.terms.hole(it.1))
        {
            return shared.cx;
        }
        let mut cx = top;
        for (&(x, _), pi) in shared.binders.iter().zip(self.beneath(ty, shared.len()).0) {
            let a = self.eval(cx, self.m.terms.children(pi)[0]);
            cx = self.bind(cx, Called::Var(x), a).0;
        }
        cx
    }

    pub fn mutual(&mut self, block: DeclId, members: &[DeclId], made: &mut Made) -> Res {
        let data = |d: &&DeclId| matches!(self.tree[**d].kind, DeclKind::Data { .. });
        match members.iter().filter(data).count() {
            _ if members.is_empty() => Ok(()),
            0 => self.declare_functions(block, members, made),
            all if all == members.len() => self.data(members, made),
            _ => Err(self.mixed_block(members)),
        }
    }

    /// The members that a declaration names, each with the place, and the constructor by which it does.
    fn members_named(&self, d: DeclId, all: &mut Vec<(DeclId, Place, Option<u32>)>) {
        self.m.meter.probe();
        let tree = self.tree;
        let (mut texts, mut pats) = (Vec::new(), Vec::new());
        let args = |it: &ArgPat| match *it {
            ArgPat::Explicit(p) | ArgPat::Named(_, p) => Some(p),
            ArgPat::PassedOver { .. } => None,
        };
        match tree[d].kind {
            DeclKind::Data { params, ty, cons } => {
                texts.extend(
                    tree[params]
                        .iter()
                        .map(|b| b.ty)
                        .chain([ty])
                        .chain(tree[cons].iter().map(|c| c.ty)),
                );
            }
            DeclKind::Function { ty, clauses } => {
                texts.push(ty);
                for c in &tree[clauses] {
                    pats.extend(tree[c.pats.unwrap_or_default()].iter().filter_map(args));
                    texts.push(c.body);
                    tree[c.wheres]
                        .iter()
                        .for_each(|&g| self.members_named(g, all));
                }
            }
            DeclKind::Open { value, .. } => texts.push(value),
            _ => {}
        }
        for t in texts {
            tree.walk(t, |t| {
                match tree[t] {
                    Text::Sibling(it) => all.push((it, tree.at(t), None)),
                    Text::OwnCon(it, k) => all.push((it, tree.at(t), Some(k))),
                    Text::Elim { cases, .. } => pats.extend(tree[cases].iter().map(|c| c.pat)),
                    _ => {}
                }
                true
            });
        }
        while let Some(p) = pats.pop() {
            match tree[p] {
                Pat::Con(head, inner) => {
                    if let PatHead::Own(it, k) = head {
                        all.push((it, tree.pat_at(p), Some(k)));
                    }
                    pats.extend(tree[inner].iter().filter_map(args));
                }
                Pat::Tuple(parts) => pats.extend(&tree[parts]),
                Pat::Record { parts, .. } => pats.extend(tree[parts].iter().map(|it| it.1)),
                _ => {}
            }
        }
    }

    /// A block of data types and functions is refused by what its members name (s4 §4.12).
    fn mixed_block(&mut self, members: &[DeclId]) -> Finding {
        let each = |&d| {
            let mut all = Vec::new();
            self.members_named(d, &mut all);
            (d, all)
        };
        let all = Map::from_iter(members.iter().map(each));
        let named = |d| all.get(&d).into_iter().flatten().copied();
        let tree = self.tree;
        let is_data = |d: DeclId| matches!(tree[d].kind, DeclKind::Data { .. });
        let mut forward = None;
        for &d in members.iter().filter(|&&d| is_data(d)) {
            let (mut functions, mut before, mut first) = (Vec::new(), Vec::new(), None);
            for (f, at, _) in named(d).filter(|it| !is_data(it.0)) {
                // (each member that is reached, with the one before it on a shortest way)
                let (mut reached, mut next) = (vec![(f, 0)], 0);
                while let Some(&(it, _)) = reached.get(next) {
                    for (to, _, by) in named(it) {
                        if to == d {
                            let way = std::iter::successors(Some(next), |&k| Some(reached[k].1))
                                .take_while(|&k| k > 0);
                            let mut through =
                                Vec::from_iter(way.map(|k| Thing::Decl(reached[k].0)));
                            through.reverse();
                            let closed = |k| ClosedByAConstructor {
                                named_by: Thing::Decl(it),
                                constructor: Thing::OwnCon(d, k),
                            };
                            let (data, function, closed_by) =
                                (Thing::Decl(d), Thing::Decl(f), by.map(closed).map(Box::new));
                            return NotASignature::InductionRecursion {
                                data,
                                function,
                                through,
                                closed_by,
                            }
                            .at(at);
                        }
                        if members.contains(&to) && reached.iter().all(|it| it.0 != to) {
                            reached.push((to, next));
                        }
                    }
                    next += 1;
                    self.m.meter.walk(members.len() as u64);
                }
                functions.extend((!functions.contains(&Thing::Decl(f))).then_some(Thing::Decl(f)));
                before.extend(reached.iter().map(|it| it.0));
                first = first.or(Some(at));
            }
            if let (Some(at), None) = (first, &forward) {
                let before = members
                    .iter()
                    .filter(|m| before.contains(m))
                    .map(|&m| Thing::Decl(m))
                    .collect();
                forward = Some(
                    Scope::MutualBlockOnlyNeedsSplitting {
                        data: Thing::Decl(d),
                        functions,
                        before,
                    }
                    .at(at),
                );
            }
        }
        if let Some(found) = forward {
            return found;
        }
        let first = *members.iter().find(|&&d| !is_data(d)).expect("a function");
        Scope::MutualBlockOfDataAndDefinitions {
            first_function: Thing::Decl(first),
        }
        .at(self.tree[first].name.at)
    }

    /// Tells what a line names. A run that is made for this line alone ends here.
