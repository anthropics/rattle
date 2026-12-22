
















                        ty = rest;
                    _ => None,
                    answered: Default::default(),
                    bound: &mut |node| bound.get(&self.trees.term(node)).copied(),
                    head = inner;
                    if let Tm::Pi(_, _, rest) = ts.get(ty) {
                    lets,
                    Tm::Var(i) if i.0 >= MARK => Some(var(i.0 - MARK + lets)),
                    ts,
                    }
                !self.facts(s, ty).pretype
                (lets, self.below(s, built))
                (Tm::Lam(..), _) => (run + 1, 0),
                (Tm::Lam(..), Tm::Lam(..)) => (0, run + 1),
                *its = its.saturating_add(written);
                _ => (binds, 0),
                false => self.under_its_binders(s, (part, run), wanted, answered),
                for _ in 0..given {
                let built = on.built(s, (t, 0), true);
                let its = &mut its[usize::from(!by_name)];
                let its = places.entry(self.trees.term(part)).or_default();
                let mut on = Building {
                matches!(ts.get(head), Tm::Var(_) | Tm::Def(..))
                named > 1 && its.free == 0 && its.weight >= LEAST && self.may_be_bound(s, node);
                None => self.built(s, (node, under), !parts.is_empty()),
                return match ts.get(t) {
                return None;
                Some(k) => var(lets - 1 - k),
                true => self.here(s, part),
                wanted.insert(node, binders);
                while let Tm::App(inner, _) | Tm::Proj(inner, _) = ts.get(head) {
                }
                }
                };
                };
            (head, given) = (f, given + 1);
            (i.0 >= under).then(|| ts.add(Tm::Var(Ix(MARK + (i.0 - under)))))
            (part != t).then(|| match anew && self.room > 0 {
            .map(|(lets, t)| {
            .zip(values.into_iter().chain([marked]))
            // (a field's type is no pretype)
            _ => (1u64, 0u64),
            _ => declared_type(self.seen, head).is_some_and(|(mut ty, _)| {
            _ if given == 0 => false,
            for (part, by_name) in within(ts, node) {
            free |= outside(part.free, binds);
            free,
            if let Some(binders) = parts.chain(own).reduce(|a, b| a | b) {
            if node == t {
            let ([named, others], its) = (places[&self.trees.term(node)], self.facts(s, node));
            let (binds, run) = match (ts.get(t), ts.get(part)) {
            let anew = (wanted.get(&part)).is_some_and(|it| it.trailing_zeros() < binds);
            let binds =
            let by_name = !parts.is_empty() && function != Some(node);
            let is_shared = met.get(&node) > Some(&1) && its.weight >= LEAST_UNDER_A_BINDER;
            let its = self.facts(s, node);
            let name = ts.name(&format!("t{}", first + k));
            let own = (is_shared && its.free != 0).then(|| 1 << its.free.trailing_zeros());
            let part = self.facts(s, part);
            let parts = parts.filter_map(|(it, binds)| Some(outside(*wanted.get(&it)?, binds)));
            let parts = ts.children_under(node).into_iter();
            let Tm::Var(i) = ts.get(node) else {
            let var = |i| ts.add(Tm::Var(Ix(i + under)));
            let written = others.saturating_add(if binds { 1 } else { named });
            node => (false, matches!(node, Tm::Pi(..) | Tm::Let(..))),
            nodes.push(node);
            pretype |= by_its_parts && part.pretype;
            pretype,
            return *answer;
            return *built;
            return *known;
            return self.below(s, t);
            return t;
            Some(match by_name.then(|| (self.bound)(node)).flatten() {
            Tm::App(f, _) => (u64::from(matches!(ts.get(f), Tm::Var(_))), 0),
            Tm::IType | Tm::CofType | Tm::PrfType(_) | Tm::SubTy(..) => (true, false),
            Tm::Proj(..) => {
            Tm::RecTy(_) | Tm::Pi(..) => !self.facts(s, t).pretype,
            Tm::Var(_) => (0, 0),
            Tm::Var(i) if i.0 < MARK => (0, 1 << i.0.min(63)),
            ts.add(Tm::Let(name, blank, value, body))
            ts.each_child(node, &mut |part| *met.entry(part).or_default() += 1);
            values.extend(binds.then_some(node));
            weight = weight.saturating_add(part.weight);
            weight,
            }
            }
            }
            }
            })
            })
            }),
            });
            };
            };
        &mut self,
        (t, run): (TmId, u32),
        // At how many places the text has each tree: where a variable may stand for it, and elsewhere. From the root down: a node is younger than its parts, so the
        // oldest node of a tree is younger than the oldest of its parts' trees.
        _ => Vec::new(),
        answer
        answered.insert((t, run), answer);
        answered: &mut Answered,
        built
        built.into_iter().rev().fold(body, |body, (k, value)| {
        facts
        facts: Map::default(),
        for (part, binds) in ts.children_under(t) {
        for node in nodes {
        for node in nodes.into_iter().rev() {
        if !wanted.contains_key(&t) || within(ts, t).is_empty() {
        if let Some(answer) = answered.get(&(t, run)) {
        if let Some(built) = self.answered[usize::from(replaces)].get(&(t, under)) {
        if let Some(known) = self.facts.get(&t) {
        if values.is_empty() {
        let (blank, body) = (ts.add(Tm::Meta(LEFT_OUT)), built.pop().expect("the body").1);
        let (mut pretype, by_its_parts) = match ts.get(t) {
        let (mut weight, mut free) = match ts.get(t) {
        let (ts, lets) = (self.ts, self.lets);
        let (ts, mut head, mut given) = (self.ts, t, 0);
        let (ts, mut nodes, mut met) = (self.ts, Vec::new(), Map::<TmId, u32>::default());
        let answer = termmap::map_nodes(ts, s, t, 0, false, &mut |s, binds, part| {
        let bound: Map<_, u32> = (values.iter().map(|it| self.trees.term(*it)).zip(0..)).collect();
        let built = termmap::map_nodes(ts, s, t, under, false, &mut |s, under, node| {
        let facts = Facts {
        let first = self.made + 1;
        let function = parts.iter().find(|it| !it.1).map(|it| it.0);
        let marked = termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, under, node| {
        let mut built = (0..)
        let mut built = Vec::from_iter(&mut built);
        let mut nodes = Vec::new();
        let mut places = Map::<TreeDigest, [u64; 2]>::default();
        let mut values = Vec::new();
        let mut wanted = Wanted::default();
        let parts = if replaces { within(ts, t) } else { Vec::new() };
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        made: 0,
        match ts.get(head) {
        nodes.retain(|node| places.insert(self.trees.term(*node), [0, 0]).is_none());
        nodes.sort_unstable();
        nodes.sort_unstable();
        places.insert(self.trees.term(marked), [0, 1]);
        room: 16 * nodes,
        s.probe();
        s.probe();
        s.probe();
        s.step();
        s: &mut S,
        seen,
        self.answered[usize::from(replaces)].insert((t, under), built);
        self.facts.insert(t, facts);
        self.made += values.len() as u32;
        self.room = self.room.saturating_sub(nodes.len());
        self.under_its_binders(s, (t, 0), &wanted, &mut Answered::default())
        Tm::App(f, u) => vec![(f, false), (u, true)],
        Tm::Pi(..)
        Tm::Pi(_, a, _) if matches!(ts.get(a), Tm::PrfType(_)) => Vec::new(),
        trees: Walk::over(ts, &ByNumber, &unrenamed),
        ts,
        ts.for_each_reachable(&[marked], |node, _| nodes.push(node));
        ts.for_each_reachable(&[t], |node, _| {
        values.reverse();
        wanted: &Wanted,
        while let Tm::App(f, _) = ts.get(head) {
        | Tm::Con(..) => Vec::from_iter(ts.children(t).into_iter().map(|part| (part, true))),
        | Tm::Lam(..)
        | Tm::Let(..)
        | Tm::Proj(..)
        | Tm::Rec(_)
        | Tm::RecTy(_)
        | Tm::The(..)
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
        });
        });
        });
        });
        };
        };
        };
    ) -> TmId {
    /// [`Self::below`] of `t`, which stands right under a run of so many λs. The `let`s go under the last of a run.
    /// `t` beneath a `let` for each part that names none of its binders, and then [`Self::below`].
    /// `t` with [`Self::here`] done under each binder that is the innermost one which a shared node names.
    /// `t`, under so many binders of the term. `replaces`: variables stand for the parts of `t` that are bound.
    /// a bit for each free index below [`MARK`]. Bit 63 stands for 63 and above, and is never cleared
    /// application of an item or a field. A variable's type is not at hand, so its application is not bound.
    /// by [`Self::built`]'s `replaces`
    /// how many `let`s have been made
    /// how many more nodes may be searched under binders
    /// the tree's nodes, without applications and unapplied variables (a `module _` block's variables are not printed)
    /// Whether antt finds the type of `t` from its text, and `_` can stand for it: neither `t` nor its type is a pretype. That holds for a record or function type, and for an
    /// which `let` binds a node, the outermost first
    answered: [Answered; 2],
    bound: &'a mut dyn FnMut(TmId) -> Option<u32>,
    facts: Map<TmId, Facts>,
    fn below<S: Steps>(&mut self, s: &mut S, t: TmId) -> TmId {
    fn built<S: Steps>(&mut self, s: &mut S, (t, under): (TmId, u32), replaces: bool) -> TmId {
    fn facts<S: Steps>(&mut self, s: &mut S, t: TmId) -> Facts {
    fn here<S: Steps>(&mut self, s: &mut S, t: TmId) -> TmId {
    fn may_be_bound<S: Steps>(&mut self, s: &mut S, t: TmId) -> bool {
    fn under_its_binders<S: Steps>(
    free.checked_shr(binds).unwrap_or(0) | free & 1 << 63
    free: u64,
    let (ts, mut nodes) = (seen.terms(), 0);
    let mut on = Sharing {
    let shared = termmap::visiting_at_most(seen.stack(), 128 * nodes as u64, |s| on.here(s, t));
    lets: u32,
    made: u32,
    match ts.get(t) {
    pretype: bool,
    room: usize,
    seen: Seen<'t>,
    shared.filter(|_| on.made > 0)
    trees: Walk<'t>,
    ts.for_each_reachable(&[t], |_, _| nodes += 1);
    ts: &'a Terms,
    ts: &'t Terms,
    weight: u64,
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`LEAST_UNDER_A_BINDER`] names. No cubical form is entered: beneath a face a term may have its type by that face alone.
//! A hover's type whose text is too long is shown with parts that stand at several places bound once: `let t1 : _ = e in …`. A type is a graph, and its tree can be
//! A part is bound if antt finds its type ([`Sharing::may_be_bound`]) and it weighs [`LEAST`]. Its `let` stands at the root, or under the innermost binder that a shared node of
//! exponentially larger: a chain of proof steps, each of which names the state before it three times.
/// `free`, of a term under `binds` binders, outside those.
/// `t` by the module's rule, in work that is linear in its graph. `None`: no part is bound.
/// A marked term is built anew beneath the first `lets` `let`s.
/// Of each node that is or holds a shared node with a free variable: the innermost binder that each of those names, as in [`Facts::free`].
/// The children of `t` in which a part may be bound, each with whether a variable may stand for it there.
/// The least weight ([`Facts`]) of a part that is bound, and of a shared node for which parts are sought under a binder.
/// While parts are sought, the variable of index `MARK + k` is the free variable `k`, under however many binders: so one part is one tree wherever it stands.
const LEAST: u64 = 3;
const LEAST_UNDER_A_BINDER: u64 = 32;
const MARK: u32 = u32::MAX / 2;
fn outside(free: u64, binds: u32) -> u64 {
fn within(ts: &Terms, t: TmId) -> Vec<(TmId, bool)> {
impl Building<'_> {
impl Sharing<'_> {
pub(super) fn bound_once(seen: Seen<'_>, t: TmId) -> Option<TmId> {
struct Building<'a> {
struct Facts {
struct Sharing<'t> {
type Wanted = Map<TmId, u64>;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::Map;
use super::by_number::ByNumber;
use super::seen::Seen;
use super::shown_as_variables::declared_type;
use super::termmap::{self, Answered, Steps};
}
}
}
}
}
}
}
}
