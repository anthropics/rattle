


























                        None => at.slots.remove(&x),
                        Some(level) => at.slots.insert(x, level),
                        Vec::from_iter(sets.iter().flat_map(|it| it.iter().copied()).chain(own));
                    && self.is_in_scope_with(ty, t)
                    // (what was put under another binder of the same slot does not hold here)
                    _ => (self.typed.get(&t).copied()).and_then(|it| self.type_of(it).ok()),
                    all.dedup();
                    all.into()
                    all.retain(|&x| Some(x) != bound);
                    all.sort_unstable();
                    at.done = done.unwrap_or(std::mem::take(&mut at.done));
                    at.parts.extend(hidden);
                    bound.parts.insert(t, ty);
                    g.edges.push(it);
                    it
                    let again = x > 0 && !at.once.insert(x);
                    let done = again.then(|| std::mem::take(&mut at.done));
                    let hidden = outer.map_or(Vec::new(), |_| self.hide(at, x));
                    let it = g.place(it);
                    let it = self.under_its_lets(at, c, body, depth + n)?;
                    let mut all =
                    let outer = at.slots.insert(x, depth).filter(|_| x > 0);
                    match outer {
                    n = 1;
                    name = Some(self.slots[x as usize].1);
                    Node::Prim(AS, &[ty, ..]) => Some(ty),
                    outer.push(bodies.insert(x, (seen.len(), self.body_under(t))));
                    self.typed.entry(goal).or_insert(it);
                    todo.push(((t, k), true));
                    };
                ([one], None, None) => Rc::clone(one),
                (_, (t, 0)) if bound.parts.contains_key(&t) => 1,
                (HEAVY.., (t, 0)) if users[it] > 1 && typed(t) => 1,
                (n.saturating_sub(1)).saturating_mul(if computes { own + A_LET } else { own - 1 });
                (own, _) => own,
                (parts.iter().filter_map(|it| self.free.0.get(it))).filter(|it| !it.is_empty()),
                .filter(|&x| x > 0 && matches!(self.slots[x as usize].0, Slot::Bound));
                .get(x as usize - 1)
                .map(|it| proofs.places(it.needs))
                .vars
                // (another row may have told the type, in terms that are not in scope wherever the part is)
                _ => break,
                _ => {
                bodies.extend(outer.pop().flatten().map(|it| (x, it)));
                bound.bodies.insert(body, (goal, all.len()));
                continue;
                continue;
                continue;
                for it in all {
                g.met[at].1 = Some([from, from + types, g.edges.len()]);
                g.order.push(at);
                goal.map(|it| self.put(at, it, 0, depth + 1)).transpose()?,
                if let Some((x, _)) = self.as_under(t) {
                if let Some(it) = self.as_a_type(of) {
                if let Some(ty) = ty.filter(|&ty| long || saved > A_LET + weight(ty))
                it,
                let all = self.with_types(t, k, bound);
                let ty = match self.node(t) {
                let types = bound.bodies.get(&t).map_or(0, |it| it.1);
                let types = types + usize::from(k == 0 && bound.parts.contains_key(&t));
                lets.entry(home).or_default().push(t);
                n = 1;
                Node::Lam(_, inner) => inner,
                Node::Prim(HERE, _) => return body,
                None => self.put(at, c, k + n, depth + n)?,
                own >= LONG && self.applied.contains(&t) && matches!(self.node(t), Node::Coe(_));
                return self.mk(Node::Let(ty, it, body));
                self.is(p), Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::App(..) | Pf::Proj(..) | Pf::At(..)
                Slot::Bound => Some(*at.slots.get(&x).ok_or_else(super::untold)?),
                Slot::For(it) => return self.put(at, it, 0, depth),
                Some((x, body)) => {
                times[it] = times[it].saturating_add(n);
                todo.extend((self.with_types(t, k, bound).into_iter().rev()).map(|it| (it, false)));
                todo.extend(g.edges[from..].iter().rev().map(|&it| (it, false)));
                todo.extend(parts.into_iter().map(|it| (it, false)));
                todo.extend(ty.map(|_| ((t, k), true)));
                todo.push(((t, k), true));
                todo.push((at, true));
                ty,
                weights[at] = (g.edges(at, 1).iter().map(each)).fold(1, u64::saturating_add);
                {
                }
                }
                }
                }
                }
                }
                };
            && (k > 0 || at.lets.is_empty() || terms.hole(t) || terms.weight(t) < 4)
            && matches!(self.typed.get(&t), Some(&Typed::Proof(p)) if !matches!(
            (_, Node::The(_, it)) => bound(t).or(bound(it)),
            (Map::<_, Vec<_>>::default(), Set::default(), Map::default());
            (Node::Lam(binder, _), Some(x)) => out.lam(x, binder, kids[0]),
            (Some(x), _) => match self.slots[x as usize].0 {
            ))
            ));
            );
            ..Default::default()
            .1
            .chain(self.parts(t, k)))
            .chain(vec![(goal, 0); n])
            .map_or(&[], |it| &self.edges[it[from]..it[2]])
            // (a call that computes is computed once under its name)
            // (a composite under a dimension would be computed at both ends)
            // (the kernel judges a closed part once)
            // (what is bound, or will be, counts as a variable)
            _ => bound(t),
            _ => None,
            _ => out.remake(t, &kids),
            _ => {}
            at.done.insert((t, k, depth), it);
            at.parts.insert(t, depth);
            bound,
            for &it in g.edges(at, 0) {
            if !ready {
            if k == 0 && bound.parts.contains_key(&t) {
            if let (true, Some((x, _))) = (ready, self.as_under(t)) {
            if let Ok(goal) = self.type_of(of) {
            if ready {
            if ready {
            if self.is_plain(t, k) || self.free.0.contains_key(&(t, k)) {
            if terms.loose(g.met[at].0.0) > 0 {
            kids.push(match self.as_under(c) {
            let ((t, k), from) = (g.met[at].0, g.edges.len());
            let ((t, k), mut n, own) = (g.met[at].0, times[at], weights[at]);
            let [of, from, to] = [of, from, to].map(|it| self.put(at, it, 0, depth + 1));
            let bound = self.as_under(t).map(|it| it.0);
            let computes = matches!(self.typed.get(&t).copied(), Some(Typed::Term(it)) if self.s.shown(it) != self.s.node(it).val && self.s.is_a_number(it));
            let each = |&it: &usize| match (weights[it], g.met[it].0) {
            let f = self.mk(Node::Lam(Binder::Term, body));
            let f = self.mk(Node::The(ty, f));
            let faces = [[self.often[2], from?], [self.often[3], to?]];
            let free = self.free_in((t, k));
            let goal = (at.bound.bodies.get(&home).filter(|_| self.is_a_proof(t))).map(|it| it.0);
            let home = inmost.map_or(whole, |it: &(usize, Tm)| it.1);
            let inmost = free.iter().filter_map(|x| bodies.get(x)).max();
            let it = self.put(at, t, 0, depth)?;
            let it = self.s.tc.m.shifted(t, depth - k - self.base, k);
            let long =
            let own = (self.as_slot(t, k))
            let parts = self.parts(t, k);
            let saved =
            let set = match (&sets[..], own, bound) {
            let sets = Vec::from_iter(
            let Some(goal) = goal else {
            let ty = bound.parts.get(&t).filter(|_| k == 0).copied();
            let ty = self.mk(Node::Pi(ty, goal));
            let ty = self.put(at, at.bound.parts[&t], 0, depth)?;
            let typed = |t| self.typed.contains_key(&t) || self.bare(t) != t;
            let x = (depth.checked_sub(level + 1)).ok_or_else(super::untold)?;
            lets,
            Node::Prim(AS, &[_, it, _]) => return self.put(at, it, 0, depth),
            Node::Prim(HERE, &[body, ..]) => return self.under_its_lets(at, t, body, depth),
            Node::Prim(UNDER, &[x, body]) => Some((self.as_slot(x, 0)?, body)),
            proofs
            return Err(Stop::Count(Count::Size));
            return Map::default();
            return Ok(it);
            return Ok(known);
            return Ok(self.mk(Node::Ext(1, of?, &faces)));
            return Ok(self.s.tc.m.out().var(x));
            return Ok(t);
            return vec![(it, 0)];
            return vec![(it, 0)];
            return Vec::new();
            self.app(f, &[it])
            self.free.0.insert((t, k), set);
            self.met.len() - 1
            self.met.push((it, None));
            self.s.toil(1 + free.len() as u64 / 8);
            self.s.toil(1 + set.len() as u64 / 4);
            size = self.bind_repeated(whole, &mut bound, false);
            size = size.saturating_add(n);
            t = match self.node(body) {
            written.push((
            |ty| (g.places.get(&(ty, 0))).map_or(terms.weight(ty).into(), |&it| weights[it]);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if (k == 0 || !self.is_plain(t, k)) && seen.insert((t, k, home)) {
            } else if g.met[at].1.is_none() && (k == 0 || !self.is_plain(t, k)) {
            } else if k == 0 && (saved > A_LET || long) && self.is_a_proof(t) == proofs {
            });
            },
            };
            };
            };
            };
        !self.in_values.contains(&t)
        (at.done).insert((t, k, depth), *done.as_ref().map_err(|_| super::untold())?);
        (its.iter()).all(|&z| own.binary_search(&z).is_ok() || place(z).is_some_and(with))
        (own.into_iter()
        *self.places.entry(it).or_insert_with(|| {
        .collect()
        // (a slot may be bound again under its binder: what it was is put back)
        // (the types that have come in may repeat what stands elsewhere)
        all
        all.iter().for_each(|it| _ = at.parts.remove(&it.0));
        all.iter().for_each(|it| _ = at.parts.remove(it));
        all.retain(|it| self.free_in((it.0, 0)).binary_search(&x).is_ok());
        at.parts.extend(outer);
        done
        first
        for &at in &g.order {
        for &at in g.order.iter().rev() {
        for (&t, depth) in all.iter().zip(depth..) {
        for ((_, of), body, all) in homes {
        for (c, n) in self.s.tc.m.terms.kids(t) {
        g
        g.edges.iter().for_each(|&it| users[it] += 1);
        homes.sort_by_key(|it| it.0.0);
        if (bound.parts).any(|t, &ty| !had.contains(t) && terms.weight(ty) >= super::HEAVY) {
        if bound.parts.is_empty() {
        if let Node::Prim(PATH, &[of, from, to, _]) = self.node(t) {
        if let Some(level) = level {
        if let Some(Slot::For(it)) = self.as_slot(t, k).map(|x| self.slots[x as usize].0) {
        if size > LARGEST && !self.s.ground {
        let (all, mut written) = (at.lets.get(&home).cloned().unwrap_or_default(), Vec::new());
        let (goal, n) = bound.bodies.get(&t).copied().unwrap_or((t, 0));
        let (mut kids, mut name) = (Vec::new(), None);
        let (mut lets, mut seen, mut bodies) =
        let (mut times, mut users) = (vec![0u64; g.met.len()], vec![0u32; g.met.len()]);
        let (node, mut out) = (self.s.tc.m.terms.node(t), self.s.tc.m.out());
        let (own, its, proofs) = (self.free_in((t, 0)), self.free_in((ty, 0)), &self.s.proofs);
        let (terms, mut size) = (self.s.tc.m.terms, 0u64);
        let body = self.put(at, body, 0, depth + all.len() as u32)?;
        let bound = |t| at.parts.get(&t).filter(|_| k == 0).copied();
        let done = self.put_parts(at, t, k, depth);
        let g = self.in_order(whole, bound);
        let had = Set::from_iter(bound.parts.sorted().into_iter().map(|it| *it.0));
        let homes = self.homes(whole, &bound);
        let lets = self.homes(whole, &bound);
        let level = match (self.as_slot(t, k), self.node(t)) {
        let marked = |(&body, all)| Some((*self.goals.get(&body)?, body, all));
        let mut all = Vec::from_iter(at.parts.sorted().into_iter().map(|it| (*it.0, *it.1)));
        let mut at = Placing {
        let mut bound = Bound::default();
        let mut g = Graph::default();
        let mut homes = Vec::from_iter(homes.sorted().into_iter().filter_map(marked));
        let mut outer = Vec::new();
        let mut size = self.bind_repeated(whole, &mut bound, false);
        let mut t = first;
        let mut todo = vec![((whole, 0), false)];
        let mut todo = vec![(first, false)];
        let mut todo = vec![(g.place((first, 0)), false)];
        let mut weights = Vec::from_iter(g.met.iter().map(|it| u64::from(terms.weight(it.0.0))));
        let outer = Vec::from_iter(all.iter().filter_map(|&t| Some((t, at.parts.remove(&t)?))));
        let over = |(c, n)| (c, if self.as_under(c).is_some() { 0 } else { k + n });
        let own = bound.parts.get(&t).filter(|_| k == 0).map(|&ty| (ty, 0));
        let place = |z| places(z)?.max();
        let places = |x: u32| {
        let terms = self.s.tc.m.terms;
        let terms = self.s.tc.m.terms;
        let weight =
        let with = |z| (own.iter().filter_map(|&x| places(x))).any(|mut it| it.any(|it| it == z));
        let x = self.as_slot(slot, 0).expect("a slot");
        lets
        match self.node(t) {
        match self.node(t) {
        Ok((written.iter().rev()).fold(body, |body, &(ty, it, goal)| {
        Ok(match (node, name) {
        self.bind_repeated(whole, &mut bound, true);
        self.free.0.get(&first).cloned().unwrap_or_default()
        self.free_in((t, 0)).binary_search(&x).is_ok()
        self.met[at]
        self.put(&mut at, whole, 0, self.base)
        self.s.owes((own.len() * its.len()) as u64 / 64);
        self.s.probe();
        self.s.probe();
        self.s.tc.m.meter.enters();
        self.s.tc.m.meter.leaves();
        self.s.tc.m.terms.kids(t).map(over).collect()
        self.s.tc.m.terms.loose(t) <= self.base + k
        self.s.toil((2 * g.order.len() + g.edges.len()) as u64);
        self.s.toil(1);
        self.s.toil(all.len() as u64);
        self.slot(self.s.tc.m.terms.var(t)?.checked_sub(k)?)
        size
        times[0] = 1;
        while let Some(((t, k), ready)) = todo.pop() {
        while let Some(((t, k), ready)) = todo.pop() {
        while let Some((_, body)) = self.as_under(t) {
        while let Some((at, ready)) = todo.pop() {
        {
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
        }
        } else if let Node::Prim(AS, &[_, it, _]) | Node::Prim(HERE, &[it, ..]) = self.node(t) {
        } else if let Some(&known) = at.done.get(&(t, k, depth)) {
        } else if self.is_plain(t, k)
        } else if self.s.tc.m.terms.loose(t) == 0 {
        } else if terms.loose(t) <= k {
        })
        })
        }))
        };
        };
        };
    /// A proof of which nothing but its type is of use, so that the kernel need not look into it again.
    /// Adds the proofs, or else the other parts, that are worth binding. Gives the size of the term once they are bound.
    /// Binds the parts that belong here. Where the type of the body is known, a proof is the argument of a λ, which hides its term.
    /// by the body under which they are bound: the parts, each after those that it names
    /// each after those that it names
    /// each with the places among the edges where its types begin, its own parts begin, and they end
    /// Its parts, and the types that are written with it.
    /// Its parts, each with the binders of a text over it. What a slot stands for is its part.
    /// No slot stands in it.
    /// Takes out the bound parts that name the slot, with their levels.
    /// The body of the run of binders that begins with this one, if it is marked; else that of this one.
    /// the level of each slot, and of each part that is bound
    /// The part, which stands under `k` binders of a text, in a context of `depth` variables that counts these.
    /// The parts of a part, with the types (0) or without (1).
    /// The parts that are bound under each body.
    /// The slot that it is, under `k` binders of a text.
    /// the slots that have been bound
    /// Whatever the type names is bound wherever the part stands.
    bodies: Map<Tm, (Tm, usize)>,
    bound: Bound,
    done: Map<(Tm, u32, u32), Tm>,
    edges: Vec<usize>,
    fn as_slot(&self, t: Tm, k: u32) -> Option<u32> {
    fn as_under(&self, t: Tm) -> Option<(u32, Tm)> {
    fn bind_repeated(&mut self, whole: Tm, bound: &mut Bound, proofs: bool) -> u64 {
    fn body_under(&self, first: Tm) -> Tm {
    fn edges(&self, at: usize, from: usize) -> &[usize] {
    fn free_in(&mut self, first: (Tm, u32)) -> Rc<[u32]> {
    fn hide(&mut self, at: &mut Placing, x: u32) -> Vec<(Tm, u32)> {
    fn homes(&mut self, whole: Tm, bound: &Bound) -> Map<Tm, Vec<Tm>> {
    fn in_order(&mut self, first: Tm, bound: &Bound) -> Graph {
    fn is_a_proof(&self, t: Tm) -> bool {
    fn is_in_scope_with(&mut self, ty: Tm, t: Tm) -> bool {
    fn is_plain(&self, t: Tm, k: u32) -> bool {
    fn parts(&self, t: Tm, k: u32) -> Vec<(Tm, u32)> {
    fn place(&mut self, it: (Tm, u32)) -> usize {
    fn put(&mut self, at: &mut Placing, t: Tm, k: u32, depth: u32) -> Try<Tm> {
    fn put_parts(&mut self, at: &mut Placing, t: Tm, k: u32, depth: u32) -> Try<Tm> {
    fn under_its_lets(&mut self, at: &mut Placing, home: Tm, body: Tm, depth: u32) -> Try<Tm> {
    fn with_types(&self, t: Tm, k: u32, bound: &Bound) -> Vec<(Tm, u32)> {
    lets: Map<Tm, Vec<Tm>>,
    met: Vec<((Tm, u32), Option<[usize; 3]>)>,
    once: Set<u32>,
    order: Vec<usize>,
    parts: Map<Tm, Tm>,
    parts: Map<Tm, u32>,
    places: Map<(Tm, u32), usize>,
    pub(super) fn names(&mut self, t: Tm, slot: Tm) -> bool {
    pub(super) fn placed(&mut self, whole: Tm) -> Try<Tm> {
    slots: Map<u32, u32>,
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
    }
    }
    }
    }
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `let`, right under the innermost binder whose variable it names.
//! From a loose term to a term of the call's context. The kernel reads a term as a tree, so a part that is repeated is bound by a
/// From so many nodes on, a composite path is not written under a dimension.
/// The most nodes that a proof by `grind` may have.
/// The parts of a term, each by the place at which it was met.
/// The parts that are bound, each with its type; and for each body under which proofs are bound, its type and their number.
/// The slots that a part names, ascending, by the part and the binders of a text over it. An inner binder has the greater slot.
/// What a `let` costs beside its type, in nodes.
const A_LET: u64 = 6;
const HEAVY: u64 = super::HEAVY as u64;
const LARGEST: u64 = 2_000_000;
const LONG: u64 = 24;
impl Graph {
impl Writer<'_, '_, '_, '_> {
pub struct Free(Map<(Tm, u32), Rc<[u32]>>);
struct Bound {
struct Graph {
struct Placing {
use antt_values::{Binder, Map, Node, Set, Tm};
use crate::grind::proof::Pf;
use crate::grind::told::Count;
use crate::grind::{Stop, Try};
use std::rc::Rc;
use super::{AS, HERE, PATH, Slot, Typed, UNDER, Writer};
}
}
}
}
}
