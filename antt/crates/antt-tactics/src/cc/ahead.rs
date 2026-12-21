// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the goal's sides need is computed ahead of the rest, once the short try has run out; and the sides as wholes.

use super::Cc;
use super::graph::{Id, Shape};
use super::means::Came;
use super::shares::Bound;
use antt_values::{Map, Set};
use std::collections::VecDeque;

/// The steps of head forms, and of reading from the outside in.
const AT_THE_HEADS: u64 = 100_000;
const OUTSIDE_IN: u64 = 500_000;
/// What one evaluation may take at first, and then, before other equations are looked at.
const PATIENCE: [u64; 2] = [2_000, 16_000];
/// After so many openings in a row a call is computed to its head form.
const OPENINGS: u32 = 16;

#[derive(Default)]
struct Needs {
    /// Calls are opened one at a time, and arguments are held against those of a like head. Else head forms alone count.
    stepwise: bool,
    /// pairs that should be joined
    pairs: Vec<[Id; 2]>,
    /// pairs with one head, one of each class of such a pair
    alike: Vec<[Id; 2]>,
    /// each pair that has been among these, with whether it was for its head
    paired: Set<([Id; 2], bool)>,
    /// the pairs of classes whose members have been compared, each with its size
    looked_at: Set<[(Id, u32); 2]>,
    /// members of the classes whose terms are computed
    classes: Vec<Id>,
    /// their terms, each with the openings that led to it
    known: Map<Id, u32>,
    queue: VecDeque<Id>,
    /// those that wait for a constructor or a record value
    stuck: Vec<Id>,
    /// those that took too long: for the goal, and beside it
    put_off: [Vec<Id>; 2],
    /// the sides of equations with their forms; those of the goal, also with constructors put in
    written: Set<Id>,
    own: Set<Id>,
    /// of each class, how many members it had when they were last gone through
    sizes: Map<Id, u32>,
    /// what is computed now is the side of an equation that the goal has not asked for
    beside: bool,
}

impl Needs {
    fn wants(&mut self, pair: [Id; 2]) {
        if self.paired.insert((pair, false)) {
            self.pairs.push(pair);
            self.classes.extend(pair);
        }
    }

    fn meets(&mut self, n: Id, openings: u32) {
        if !self.known.contains_key(&n) {
            self.known.insert(n, openings);
            self.queue.push_back(n);
        }
    }
}

impl Cc<'_, '_, '_> {
    /// The fields, the laws, and head forms. Whether the sides are joined.
    pub fn ahead(&mut self) -> bool {
        self.shares.anew(false);
        self.takes_the_fields();
        self.s.laws.on = true;
        self.folds_literals();
        self.close() || self.by_need(false, AT_THE_HEADS, self.for_search)
    }

    /// The same ahead of the whole shares, for the sides whose head forms took too long. A part of such a side may take longer yet.
    pub fn ahead_at_length(&mut self) -> bool {
        self.shares.ran_out && !self.an_entry_waits() && self.by_need(false, AT_THE_HEADS, true)
    }

    /// One opening at a time, from the goal's sides inward.
    pub fn outside_in(&mut self) -> Result<(), Came> {
        self.tries_aside(OUTSIDE_IN, |cc| cc.by_need(true, OUTSIDE_IN, false))
    }

    /// Computes what the goal needs, then the sides of other equations, the cheap first.
    /// `at_length`: at the last, no bound breaks off a side that is written.
    fn by_need(&mut self, stepwise: bool, steps: u64, at_length: bool) -> bool {
        let mut needs = Needs {
            stepwise,
            ..Needs::default()
        };
        needs.wants(self.goal.sides);
        needs.own.extend(self.goal.sides);
        (needs.written).extend(self.s.equations.iter().flat_map(|it| it.sides));
        let (until, mut turn) = (self.tc.steps() + steps, 0);
        let (mut projected, mut others, mut listed) = (None, Vec::new(), 0);
        let mut last = 0..1 + usize::from(at_length);
        let joined = loop {
            let left = until.saturating_sub(self.tc.steps());
            let shared = left / (1 + needs.queue.len().min(2) as u64 / 2);
            self.shares.patience = Some(PATIENCE.get(turn).map_or(shared, |&it| it.min(left)));
            if self.close() {
                break true;
            } else if left == 0 {
                self.shares.ran_out = true;
                break false;
            } else if let Some(n) = needs.queue.pop_front() {
                let written = needs.written.contains(&n) || needs.own.contains(&n);
                if at_length && turn == PATIENCE.len() && written {
                    self.shares.patience = None;
                }
                self.computes_for(&mut needs, n);
            } else if self.follows_up(&mut needs) {
            } else if let Some(n) = projected
                .get_or_insert_with(|| self.projected_in_the_goal())
                .pop()
            {
                needs.classes.push(n);
            } else if turn == 0 && !needs.put_off[0].is_empty() {
                turn = 1;
                needs.queue.extend(needs.put_off[0].drain(..));
            } else if let Some(n) = others.pop() {
                (turn, needs.beside) = (turn.max(1), true);
                needs.written.insert(n);
                needs.meets(n, 0);
            } else if listed < self.s.equations.len() {
                (listed, others) = (self.s.equations.len(), self.other_sides(!stepwise));
                others.retain(|it| !needs.known.contains_key(it));
            } else if at_length && !std::mem::replace(&mut self.shares.reads_long_types, true) {
            } else if let Some(k) = last.next() {
                (turn, needs.beside) = (2, k == 1);
                needs.queue.extend(needs.put_off[k].drain(..));
            } else {
                break false;
            }
        };
        self.shares.patience = None;
        self.shares.ran_out |= needs.put_off.iter().any(|it| !it.is_empty());
        joined || {
            let all = self.projected_in_the_goal();
            all.into_iter()
                .for_each(|n| _ = self.reads_the_field(n, true));
            self.close()
        }
    }

    /// The term's next form; if it has none, what it waits for is needed.
    fn computes_for(&mut self, needs: &mut Needs, n: Id) {
        let openings = needs.known[&n];
        self.shares.lost_patience = false;
        // (what names no variable waits for nothing, and is computed to its end)
        let closed = self.tc.m.terms.loose(self.s.graph[n].term) == 0;
        let opens = needs.stepwise && openings < OPENINGS && !closed;
        let form = match opens || self.s.forms.is_opened(n) {
            true => self.opens(n).filter(|&it| it != n),
            false => None,
        };
        let form = match form {
            None if self.shares.lost_patience => None,
            None if closed => self.normalizes(n).or_else(|| self.at_its_head(n)),
            None => self.at_its_head(n),
            form => form,
        };
        if self.shares.lost_patience {
            return needs.put_off[usize::from(needs.beside)].push(n);
        }
        let form = form.filter(|&it| it != n);
        form.into_iter()
            .for_each(|it| needs.meets(it, openings + 1));
        for it in [&mut needs.written, &mut needs.own] {
            it.extend(form.filter(|_| it.contains(&n)));
        }
        let shape = self.s.graph[n].shape;
        if let (Shape::Proj(_), None) = (shape, form) {
            needs.classes.push(self.s.graph.parts(n)[0]);
        }
        if matches!(shape, Shape::App | Shape::Proj(_)) {
            let on = self.waits_on(n).unwrap_or_default();
            needs
                .stuck
                .extend((form.is_none() || !on.is_empty()).then_some(n));
            needs.classes.extend(on);
        }
    }
