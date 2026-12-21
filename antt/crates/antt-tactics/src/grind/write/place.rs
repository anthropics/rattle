// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a loose term to a term of the call's context. The kernel reads a term as a tree, so a part that is repeated is bound by a
//! `let`, right under the innermost binder whose variable it names.

use super::{AS, HERE, PATH, Slot, Typed, UNDER, Writer};
use crate::grind::proof::Pf;
use crate::grind::told::Count;
use crate::grind::{Stop, Try};
use antt_values::{Binder, Map, Node, Set, Tm};
use std::rc::Rc;

/// The most nodes that a proof by `grind` may have.
const LARGEST: u64 = 2_000_000;
/// What a `let` costs beside its type, in nodes.
const A_LET: u64 = 6;
/// From so many nodes on, a composite path is not written under a dimension.
const LONG: u64 = 24;
const HEAVY: u64 = super::HEAVY as u64;

/// The slots that a part names, ascending, by the part and the binders of a text over it. An inner binder has the greater slot.
#[derive(Default)]
pub struct Free(Map<(Tm, u32), Rc<[u32]>>);

/// The parts that are bound, each with its type; and for each body under which proofs are bound, its type and their number.
#[derive(Default)]
struct Bound {
    parts: Map<Tm, Tm>,
    bodies: Map<Tm, (Tm, usize)>,
}

/// The parts of a term, each by the place at which it was met.
#[derive(Default)]
struct Graph {
    /// each with the places among the edges where its types begin, its own parts begin, and they end
    met: Vec<((Tm, u32), Option<[usize; 3]>)>,
    places: Map<(Tm, u32), usize>,
    edges: Vec<usize>,
    /// each after those that it names
    order: Vec<usize>,
}

impl Graph {
    fn place(&mut self, it: (Tm, u32)) -> usize {
        *self.places.entry(it).or_insert_with(|| {
            self.met.push((it, None));
            self.met.len() - 1
        })
    }

    /// The parts of a part, with the types (0) or without (1).
    fn edges(&self, at: usize, from: usize) -> &[usize] {
        self.met[at]
            .1
            .map_or(&[], |it| &self.edges[it[from]..it[2]])
    }
}

#[derive(Default)]
struct Placing {
    bound: Bound,
    /// by the body under which they are bound: the parts, each after those that it names
    lets: Map<Tm, Vec<Tm>>,
    /// the level of each slot, and of each part that is bound
    slots: Map<u32, u32>,
    parts: Map<Tm, u32>,
    /// the slots that have been bound
    once: Set<u32>,
    done: Map<(Tm, u32, u32), Tm>,
}

impl Writer<'_, '_, '_, '_> {
    /// The slot that it is, under `k` binders of a text.
    fn as_slot(&self, t: Tm, k: u32) -> Option<u32> {
        self.slot(self.s.tc.m.terms.var(t)?.checked_sub(k)?)
    }

    fn as_under(&self, t: Tm) -> Option<(u32, Tm)> {
        match self.node(t) {
            Node::Prim(UNDER, &[x, body]) => Some((self.as_slot(x, 0)?, body)),
            _ => None,
        }
    }

    /// No slot stands in it.
    fn is_plain(&self, t: Tm, k: u32) -> bool {
        self.s.tc.m.terms.loose(t) <= self.base + k
    }

    /// Its parts, each with the binders of a text over it. What a slot stands for is its part.
    fn parts(&self, t: Tm, k: u32) -> Vec<(Tm, u32)> {
        if let Some(Slot::For(it)) = self.as_slot(t, k).map(|x| self.slots[x as usize].0) {
            return vec![(it, 0)];
        } else if let Node::Prim(AS, &[_, it, _]) | Node::Prim(HERE, &[it, ..]) = self.node(t) {
            return vec![(it, 0)];
        } else if self.s.tc.m.terms.loose(t) == 0 {
            // (the kernel judges a closed part once)
            return Vec::new();
        }
        let over = |(c, n)| (c, if self.as_under(c).is_some() { 0 } else { k + n });
        self.s.tc.m.terms.kids(t).map(over).collect()
    }

    fn free_in(&mut self, first: (Tm, u32)) -> Rc<[u32]> {
        let mut todo = vec![(first, false)];
        while let Some(((t, k), ready)) = todo.pop() {
            if self.is_plain(t, k) || self.free.0.contains_key(&(t, k)) {
                continue;
            }
            let parts = self.parts(t, k);
            if !ready {
                todo.push(((t, k), true));
                todo.extend(parts.into_iter().map(|it| (it, false)));
                continue;
            }
            let own = (self.as_slot(t, k))
                .filter(|&x| x > 0 && matches!(self.slots[x as usize].0, Slot::Bound));
            let sets = Vec::from_iter(
                (parts.iter().filter_map(|it| self.free.0.get(it))).filter(|it| !it.is_empty()),
            );
            let bound = self.as_under(t).map(|it| it.0);
            let set = match (&sets[..], own, bound) {
                ([one], None, None) => Rc::clone(one),
                _ => {
                    let mut all =
                        Vec::from_iter(sets.iter().flat_map(|it| it.iter().copied()).chain(own));
                    all.retain(|&x| Some(x) != bound);
                    all.sort_unstable();
                    all.dedup();
                    all.into()
                }
            };
            self.s.toil(1 + set.len() as u64 / 4);
            self.free.0.insert((t, k), set);
        }
        self.free.0.get(&first).cloned().unwrap_or_default()
    }

    pub(super) fn names(&mut self, t: Tm, slot: Tm) -> bool {
        let x = self.as_slot(slot, 0).expect("a slot");
        self.free_in((t, 0)).binary_search(&x).is_ok()
    }

    /// Its parts, and the types that are written with it.
    fn with_types(&self, t: Tm, k: u32, bound: &Bound) -> Vec<(Tm, u32)> {
        let own = bound.parts.get(&t).filter(|_| k == 0).map(|&ty| (ty, 0));
        let (goal, n) = bound.bodies.get(&t).copied().unwrap_or((t, 0));
        (own.into_iter()
            .chain(vec![(goal, 0); n])
            .chain(self.parts(t, k)))
        .collect()
    }

    fn in_order(&mut self, first: Tm, bound: &Bound) -> Graph {
        let mut g = Graph::default();
        let mut todo = vec![(g.place((first, 0)), false)];
        while let Some((at, ready)) = todo.pop() {
            let ((t, k), from) = (g.met[at].0, g.edges.len());
            if ready {
                g.order.push(at);
            } else if g.met[at].1.is_none() && (k == 0 || !self.is_plain(t, k)) {
                let all = self.with_types(t, k, bound);
                let types = bound.bodies.get(&t).map_or(0, |it| it.1);
                let types = types + usize::from(k == 0 && bound.parts.contains_key(&t));
                for it in all {
                    let it = g.place(it);
                    g.edges.push(it);
                }
                g.met[at].1 = Some([from, from + types, g.edges.len()]);
                todo.push((at, true));
                todo.extend(g.edges[from..].iter().rev().map(|&it| (it, false)));
            }
        }
        self.s.toil((2 * g.order.len() + g.edges.len()) as u64);
        g
    }

    /// A proof of which nothing but its type is of use, so that the kernel need not look into it again.
    fn is_a_proof(&self, t: Tm) -> bool {
        !self.in_values.contains(&t)
            && matches!(self.typed.get(&t), Some(&Typed::Proof(p)) if !matches!(
                self.is(p), Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::App(..) | Pf::Proj(..) | Pf::At(..)
            ))
    }

    /// Adds the proofs, or else the other parts, that are worth binding. Gives the size of the term once they are bound.
    fn bind_repeated(&mut self, whole: Tm, bound: &mut Bound, proofs: bool) -> u64 {
        let g = self.in_order(whole, bound);
        let (terms, mut size) = (self.s.tc.m.terms, 0u64);
        let mut weights = Vec::from_iter(g.met.iter().map(|it| u64::from(terms.weight(it.0.0))));
        let (mut times, mut users) = (vec![0u64; g.met.len()], vec![0u32; g.met.len()]);
        g.edges.iter().for_each(|&it| users[it] += 1);
        for &at in &g.order {
            // (what is bound, or will be, counts as a variable)
            let typed = |t| self.typed.contains_key(&t) || self.bare(t) != t;
            let each = |&it: &usize| match (weights[it], g.met[it].0) {
                (_, (t, 0)) if bound.parts.contains_key(&t) => 1,
                (HEAVY.., (t, 0)) if users[it] > 1 && typed(t) => 1,
                (own, _) => own,
            };
            if terms.loose(g.met[at].0.0) > 0 {
                weights[at] = (g.edges(at, 1).iter().map(each)).fold(1, u64::saturating_add);
            }
        }
        let weight =
            |ty| (g.places.get(&(ty, 0))).map_or(terms.weight(ty).into(), |&it| weights[it]);
        times[0] = 1;
        for &at in g.order.iter().rev() {
            let ((t, k), mut n, own) = (g.met[at].0, times[at], weights[at]);
            // (a call that computes is computed once under its name)
            let computes = matches!(self.typed.get(&t).copied(), Some(Typed::Term(it)) if self.s.shown(it) != self.s.node(it).val && self.s.is_a_number(it));
            let saved =
                (n.saturating_sub(1)).saturating_mul(if computes { own + A_LET } else { own - 1 });
            // (a composite under a dimension would be computed at both ends)
            let long =
                own >= LONG && self.applied.contains(&t) && matches!(self.node(t), Node::Coe(_));
            if k == 0 && bound.parts.contains_key(&t) {
                n = 1;
            } else if k == 0 && (saved > A_LET || long) && self.is_a_proof(t) == proofs {
                let ty = match self.node(t) {
                    Node::Prim(AS, &[ty, ..]) => Some(ty),
                    _ => (self.typed.get(&t).copied()).and_then(|it| self.type_of(it).ok()),
                };
                // (another row may have told the type, in terms that are not in scope wherever the part is)
