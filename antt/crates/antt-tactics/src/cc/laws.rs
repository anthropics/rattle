// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The laws of constructors: each is injective in the fields whose types name no earlier one, and two are apart.
//! Equal record values have equal fields. A use of a law is an equation, whose proof is read when the goal's proof takes it.

use super::graph::{Id, Met, Place, Shape};
use super::proof::Proof;
use super::shares::Bound;
use super::{By, Cc, Equation};
use antt_values::{ConId, Map, Node, Set, Tm, Val, View};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Law {
    /// the field of this number
    Injective(u32),
    Apart,
    EqualFields(u32),
}

/// Why nothing was concluded, or not of a field.
#[derive(Clone, Copy, PartialEq)]
pub enum Not {
    PathConstructor,
    Dependent(u32),
    IllTyped,
    OpenEntry,
}

#[derive(Clone, Default)]
pub struct Laws {
    pub on: bool,
    pub of_records: bool,
    /// the uses that were found
    uses: Map<([Id; 2], Law), u32>,
    /// pairs from which nothing follows, since the proof that they are equal is refused
    pub refused: Set<[Id; 2]>,
    pub not_concluded: Vec<([Id; 2], Not)>,
    /// the literals whose outermost constructor has been written out
    pub peeled: Set<Id>,
    /// the first two different literals that were joined
    pub literals: Option<[Id; 2]>,
    pub broken_off: bool,
    /// the steps that went into proofs of their own, and whether these have met the bound
    proving: u64,
    given_up: bool,
    /// of a term that a use has for a side, how many uses lie one under another there
    depth: Map<Id, u64>,
}

impl Cc<'_, '_, '_> {
    /// Uses the laws in the classes where such terms have met, until one has given something. Whether one has.
    pub fn uses_laws(&mut self) -> bool {
        let unions = |cc: &Self| (cc.s.classes.waiting(), cc.s.classes.unions);
        let before = unions(self);
        let on = self.s.laws.on && !self.s.laws.given_up;
        while on && unions(self) == before && !self.s.classes.met.is_empty() {
            if self.shares.left(Bound::StepsOfLaws) == 0 {
                self.breaks_off();
                return false;
            }
            let class = self.s.classes.met.pop_front().expect("a class");
            self.on_share(Bound::StepsOfLaws, |cc| cc.relates(class));
        }
        unions(self) != before
    }

    fn breaks_off(&mut self) {
        if !std::mem::replace(&mut self.s.laws.broken_off, true) {
            self.shares.met(Bound::StepsOfLaws);
        }
    }

    /// The proof is refused. If a use of a law in it has no proof of its own, the classes are made anew without it, and its steps come back;
    /// if the steps for such proofs are spent, without any law. Then: whether the sides are still joined.
    pub fn gives_up_a_law(&mut self, proof: &Proof) -> Option<bool> {
        let premise = |it: &(u32, _)| match self.s.equations[it.0 as usize].by {
            By::Law { from, .. } => from,
            _ => unreachable!("a law's"),
        };
        let all = Vec::from_iter(proof.laws.iter().map(premise));
        let (before, began) = ((!all.is_empty()).then(|| self.s.clone())?, self.tc.steps());
        let left = Bound::StepsOfLaws
            .most()
            .saturating_sub(before.laws.proving);
        let refused = |cc: &mut Self| all.into_iter().find(|&it| !cc.are_shown_equal(it));
        match crate::tc::within(self, |cc| cc.tc, left, refused) {
            Some(None) => {
                self.s.laws.proving += self.tc.steps() - began;
                return None;
            }
            Some(Some(from)) => {
                self.s.laws.refused.insert(from);
                self.not_concluded(from, Not::IllTyped);
            }
            None => {
                self.s = before;
                self.s.laws.given_up = true;
                self.breaks_off();
            }
        }
        self.shares.gets_back(Bound::StepsOfLaws);
        let joined = self.closes_anew();
        self.s.laws.proving += self.tc.steps() - began;
        Some(joined)
    }

    /// Has the laws look at every class again.
    pub fn laws_look_again(&mut self) {
        let s = &mut self.s;
        for n in s.graph.ids() {
            if s.classes.root(n) == n && s.classes.built(n).len() > 1 {
                s.classes.apart(n).1 = 0;
                s.classes.met.push_back(n);
            }
        }
    }

    /// Holds each term that is new to the class against those that stand apart in it: one of each type, but where a proof was refused.
    fn relates(&mut self, class: Id) {
        let (mut kept, held) = std::mem::take(self.s.classes.apart(class));
        let mut new = kept.split_off(held);
        new.sort();
        for y in new {
            if !self.s.laws.of_records && matches!(self.s.graph[y].shape, Shape::Rec(_)) {
                kept.push(y);
                continue;
            }
            self.tc.spend(1 + kept.len() as u64);
            let serves = (0..kept.len()).filter(|&k| self.held_against(kept[k], y));
            match serves.min() {
                // (the one that was met first stands for both)
                Some(k) if !self.s.graph.is_literal(y) => kept[k] = kept[k].min(y),
                Some(_) => {}
                None if !self.s.laws.refused.is_empty() && self.held_against_another(y) => {}
                None => kept.push(y),
            }
        }
        let held = kept.len();
        *self.s.classes.apart(class) = (kept, held);
    }

    fn held_against_another(&mut self, y: Id) -> bool {
        let all = self.s.classes.built(y).len();
        self.tc.spend(all as u64);
        (0..all).any(|k| {
            let x = self.s.classes.built(y)[k];
            x < y && self.held_against(x, y)
        })
    }

    /// Whether the laws have said all that they say of the second by saying it of the first.
    fn held_against(&mut self, x: Id, y: Id) -> bool {
        let (graph, pair) = (&self.s.graph, [x.min(y), x.max(y)]);
        let serves = match pair.map(|it| graph[it].shape) {
            _ if self.s.laws.refused.contains(&pair) => false,
            [Shape::Con(c), Shape::Con(d)] => self.constructors(pair, [c, d]),
            [Shape::Rec(a), Shape::Rec(b)] => a == b && self.records(pair),
            [Shape::Rec(_), _] | [_, Shape::Rec(_)] => false,
            _ => {
                let literals = pair.map(|it| graph.is_literal(it));
                if literals == [true; 2] {
                    self.s.laws.literals.get_or_insert(pair);
                }
                // (the constructor's application speaks for the literal from here on)
                (pair.into_iter().zip(literals))
                    .for_each(|(it, is)| _ = is.then(|| self.peels(it)));
                self.s.graph.is_literal(y)
