// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs with named binders, written out at the end: a split that is not needed is dropped, and no index has to move.

use super::Call;
use super::atoms::Atom;
use super::kit::{K, Numerals};
use super::write::{self, Asked, Ex, Plan, Says, Shared};
use crate::int::Int;
use crate::linear::Refutation;
use antt_values::{Binder, ConId, Cx, Map, Name, Node as Tn, Set, Tm, Val, View};
use std::rc::Rc;

/// A proof or another term, by its place in [`Proofs`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Pf(pub u32);

/// A name of ours, for a variable that [`Node::Lam`] or [`Node::Let`] binds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Own(pub u32);

#[derive(Clone)]
pub enum Node {
    /// a term under so many variables: of the call's context, or of one under the goal's binders
    Tm(Tm, u32),
    /// a value of the context in which the proof is written, read back with its calls folded
    Val(Val),
    /// a number: so, or over its atoms as they are shown
    Number(Val),
    Ex(Ex),
    Own(Own),
    App(Pf, Vec<Pf>),
    Proj(Pf, Name),
    /// a constructor with one field
    Con(ConId, Pf),
    Rec(Vec<(Name, Pf)>),
    Lam(Own, Pf),
    /// the name, its type, what it stands for, and the body
    Let(Own, Pf, Pf, Pf),
    /// The type of a sum, in head form; the goal, which names no binder; the cases; the term that is taken apart.
    Cases(Val, Pf, [(Own, Pf); 2], Pf),
    /// the type of an equation of numbers
    Equal([Pf; 2]),
    /// that a number equals itself
    Refl(Pf),
    /// an equation of numbers, times a number
    Times(Pf, Pf),
    /// that two numbers multiply out alike
    Same(Ex, Ex),
    /// ⊥; it is written only if the proof stands
    Refuted(Rc<Refuted>),
    /// Splits whose cases end in this order, or else in ⊥; the type in which they end; a case, closed by a proof of ⊥.
    /// The order is denied case by case, so that what a case uses stands under no function into ⊥ where that can be helped:
    /// conversion compares no such functions, and would solve no blank in them.
    Ends(Option<End>, Pf),
    End,
    Closes(Pf),
}

/// An order, the name of its denial, and what it says if the denial is used.
#[derive(Clone, Copy)]
pub struct End {
    pub sides: [Pf; 2],
    pub denied: Own,
    pub says: Option<Says>,
}

/// A refutation, with the facts that it uses by their places among the solver's constraints, and what the unknowns stand for.
pub struct Refuted {
    pub by: Refutation,
    pub facts: Vec<(usize, Says, Pf)>,
    pub unknowns: Rc<Vec<Ex>>,
}

#[derive(Default)]
pub struct Proofs {
    nodes: Vec<Node>,
    owns: u32,
    /// What is proved once and used often: its name, type and proof. [`Call::written`] binds those that the term uses, in this order.
    shared: Vec<(Own, Pf, Pf)>,
    numbers: Map<Val, Pf>,
}

/// The writing of one proof: its context, the level of each name, and the terms of what names none, by depth.
struct Writing {
    cx: Cx,
    levels: Map<Own, u32>,
    values: Map<Val, Tm>,
    numbers: Map<Ex, Tm>,
    /// What the refutations use. Those that are marked stand in the shared environment, which has the level `rho`.
    plans: Map<Pf, (Option<Plan>, bool)>,
    shared: Shared,
    rho: u32,
    end: Option<End>,
    /// The numbers that stand under a binder of the proof. They are bound next to the context, before the environment, so that no closure
    /// of the proof names more of the context than numbers and facts: proofs at equal numbers are congruent.
    named: Vec<Result<Val, Ex>>,
    level_of: Map<Result<Val, Ex>, u32>,
}

impl Refuted {
    fn asked<T>(
        &self,
        (exs, goal): (&write::Exs, Option<(Says, usize)>),
        work: impl FnOnce(&Asked) -> T,
    ) -> T {
        let place = |row| self.facts.binary_search_by_key(&row, |it| it.0);
        work(&Asked {
            exs,
            facts: &Vec::from_iter(self.facts.iter().map(|it| it.1)),
            rows: &|row| vec![(place(row).expect("a row that is used"), Int::ONE)],
            vars: &self.unknowns,
            goal,
        })
    }
}

impl Node {
    fn parts(&self) -> Vec<Pf> {
        match self {
            Node::Tm(..) | Node::Val(_) | Node::Ex(_) | Node::Own(_) | Node::Same(..) => Vec::new(),
            Node::End | Node::Number(_) => Vec::new(),
            Node::Ends(_, it) => vec![*it],
            Node::App(f, args) => [&[*f], &args[..]].concat(),
            Node::Proj(it, _) | Node::Con(_, it) | Node::Lam(_, it) => vec![*it],
            Node::Refl(it) | Node::Closes(it) => vec![*it],
            Node::Rec(all) => all.iter().map(|it| it.1).collect(),
            Node::Let(_, ty, it, body) => vec![*ty, *it, *body],
            Node::Cases(_, goal, [a, b], on) => vec![*goal, a.1, b.1, *on],
            Node::Times(a, b) | Node::Equal([a, b]) => vec![*a, *b],
            Node::Refuted(it) => it.facts.iter().map(|it| it.2).collect(),
        }
    }
}

impl Call<'_, '_, '_> {
    pub fn pf(&mut self, node: Node) -> Pf {
        self.proofs.nodes.push(node);
        Pf(self.proofs.nodes.len() as u32 - 1)
    }

    /// A new name, and the variable.
    pub fn own(&mut self) -> (Own, Pf) {
        self.proofs.owns += 1;
        let it = Own(self.proofs.owns);
        (it, self.pf(Node::Own(it)))
    }

    /// The member of the kit, applied.
    pub fn by(&mut self, k: K, args: &[Pf]) -> Pf {
        let head = self.kit.call(self.tc, k, &[]);
        let head = self.pf(Node::Tm(head, 0));
        self.pf(Node::App(head, args.to_vec()))
    }

    /// A name for the proof, of the type `ty`, which uses no name but those of earlier shared proofs.
    pub fn shared(&mut self, ty: Val, proof: Pf) -> Pf {
        let ((name, it), ty) = (self.own(), self.pf(Node::Val(ty)));
        self.proofs.shared.push((name, ty, proof));
        it
    }

    /// The number as a term: as it is written, unless that is long.
    pub fn written_number(&mut self, cx: Cx, v: Val) -> Pf {
        if let Some(&known) = self.proofs.numbers.get(&v) {
            return known;
        }
        let node = match self.is_short(v) {
            true => Node::Number(v),
            false => Node::Ex(self.number(cx, v, false)),
        };
        let it = self.pf(node);
        self.proofs.numbers.insert(v, it);
        it
    }

    /// The names that occur in the proof.
    fn names_in(&mut self, proof: Pf, seen: &mut Set<Pf>, names: &mut Set<Own>) {
        let mut todo = vec![proof];
        while let Some(it) = todo.pop() {
            if seen.insert(it) {
                let node = &self.proofs.nodes[it.0 as usize];
                if let Node::Own(name) = node {
                    names.insert(*name);
                }
                todo.extend(node.parts());
                self.toil(1);
            }
        }
    }

    /// The proof as a term of `cx`. It uses no name but those of shared proofs.
    pub fn written(&mut self, cx: Cx, mut proof: Pf) -> Tm {
        self.enters(cx);
        if !self.proofs.shared.is_empty() {
            let (mut seen, mut names) = (Set::default(), Set::default());
            self.names_in(proof, &mut seen, &mut names);
            for k in (0..self.proofs.shared.len()).rev() {
                let (name, ty, it) = self.proofs.shared[k];
                if names.contains(&name) {
                    self.names_in(it, &mut seen, &mut names);
                    proof = self.pf(Node::Let(name, ty, it, proof));
                }
            }
        }
        let mut w = Writing {
            cx,
            levels: Map::default(),
            values: Map::default(),
            numbers: Map::default(),
            plans: Map::default(),
            shared: Shared::default(),
            rho: 0,
            end: None,
            named: Vec::new(),
            level_of: Map::default(),
        };
        let (shares, mut lets) = (self.planned(&mut w, proof), Vec::new());
        for (it, level) in std::mem::take(&mut w.named).into_iter().zip(cx.depth..) {
            lets.push([self.kit.nat.1, self.named_or_written(&mut w, it, level)]);
            w.level_of.insert(it, level);
        }
        w.rho = cx.depth + lets.len() as u32;
        if shares {
            let (atoms, rho) = (w.shared.atoms().to_vec().into_iter(), w.rho);
            let atoms = Vec::from_iter(atoms.map(|x| self.atom_term(&mut w, x, rho)));
            lets.push(w.shared.environment(self.tc, &mut self.kit, &atoms));
        }
        let body = self.term(&mut w, proof, cx.depth + lets.len() as u32);
        (lets.into_iter()).rfold(body, |body, [ty, it]| self.tc.mk(Tn::Let(ty, it, body)))
    }

    /// Whether some refutation in the proof stands in the shared environment.
    fn planned(&mut self, w: &mut Writing, proof: Pf) -> bool {
        let (mut todo, mut seen, mut any) = (vec![(proof, None, false)], Set::default(), false);
        let mut named = Set::default();
        while let Some((at, end, mut bound)) = todo.pop() {
            if !seen.insert((at, bound)) {
                continue;
            }
            self.toil(1);
            let (node, exs) = (&self.proofs.nodes[at.0 as usize], &self.known.exs);
            let inner = if let Node::Ends(it, _) = node {
                *it
            } else {
                end
            };
            let binds = bound || matches!(node, Node::Lam(..) | Node::Cases(..));
            todo.extend(node.parts().into_iter().rev().map(|it| (it, inner, binds)));
            let sides = end.into_iter().flat_map(|it: End| it.sides);
            let (plan, all) = match node {
                &Node::Number(v) => {
                    let wanted = bound && !self.is_a_name(v) && named.insert(Ok(v));
                    w.named.extend(wanted.then_some(Ok(v)));
                    continue;
                }
                Node::Ex(e) => {
                    (w.named).extend((bound && named.insert(Err(*e))).then_some(Err(*e)));
                    continue;
