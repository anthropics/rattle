// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What large solutions cost where they are written many times: which are to be functions of their own, and which values are
//! left to a blank until a term is finished.

use crate::blank::Open;
use crate::globals::ConId;
use crate::hash::{Map, Set};
use crate::machine::Machine;
use crate::read::Ren;
use crate::scope::Cx;
use crate::term::{BlankId, Node, Tm};
use crate::value::*;
use crate::view::Sort;

/// In the build that tries them, all ways of sharing are taken at once.
pub const ALWAYS: bool = cfg!(antt_all_shared);
/// So many blanks make a chain; from this weight on a solution is large.
const MANY: usize = if ALWAYS { 1 } else { 8 };
const LARGE: u32 = if ALWAYS { 4 } else { 64 };
/// So many values are read where they are met.
pub(crate) const MUCH: usize = if ALWAYS { 8 } else { 1 << 14 };

impl<'h> Machine<'h> {
    /// Would the term with all solutions put in be many times as large as they are?
    fn outgrows(&mut self, t: Tm) -> bool {
        self.blanks.solved.len() >= MANY
            && (ALWAYS || {
                let (mut size, mut work) = self.parts_of(t);
                let (cost, mut seen) = (self.cost_with(size, &work), Set::default());
                while let Some((id, _)) = work.pop().filter(|_| cost > 8 * size + (1 << 12)) {
                    if seen.insert(id) {
                        let t = self.bare(id).text();
                        let (more, named) = self.parts_of(t);
                        size += more;
                        work.extend(named);
                    }
                }
                cost > 8 * size + (1 << 12)
            })
    }

    /// The size of a text, and the solved blanks in it, once for each place at which they are another text, and whether they are
    /// applied there.
    fn parts_of(&mut self, t: Tm) -> (u64, Vec<(BlankId, bool)>) {
        let (mut seen, mut work) = (std::mem::take(&mut self.reading.seen), vec![t]);
        let (mut size, mut solved) = (0, Vec::new());
        while let Some(t) = work.pop() {
            if !self.terms.hole(t) {
                size += u64::from(self.terms.weight(t));
            } else if seen.insert(t) {
                size += 1;
                work.extend(self.terms.children(t));
                let head = self.terms.app(t).map_or(t, |it| it.0);
                match self.node(head) {
                    Node::Blank(id) if self.solution(id).is_some() => solved.push((id, head != t)),
                    Node::Moved(inner, _) if head == t => work.push(inner),
                    _ => {}
                }
            }
        }
        seen.clear();
        self.reading.seen = seen;
        (size, solved)
    }

    fn cost_with(&mut self, size: u64, solved: &[(BlankId, bool)]) -> u64 {
        solved.iter().fold(size, |all, &(id, applied)| {
            let (cost, t) = (self.cost_of_solution(id), self.bare(id).text());
            // (a closed term is written once, wherever it stands)
            let once = !applied && self.terms.loose(t) == 0;
            all.saturating_add(if once { 1 + cost / 8 } else { cost })
        })
    }

    fn cost_of_solution(&mut self, id: BlankId) -> u64 {
        let (known, now) = (self.row(id).cost, self.moves() + 1);
        if known.1 == now || known.1 == u32::MAX {
            return known.0;
        }
        self.deeper();
        let t = self.bare(id).text();
        let (size, solved) = self.parts_of(t);
        let cost = self.through_solution((4, id), 0, |m| m.cost_with(size, &solved));
        let lasts = self.open_in_term(t) == Open::Nothing;
        self.row_mut(id).cost = (cost, if lasts { u32::MAX } else { now });
        cost
    }

    /// Of a term that would outgrow its parts: the large solutions that are applied, stand away from their contexts, or are
    /// links of a chain of types, at two places or more; each after those that it names.
    pub fn applied_twice(&mut self, t: Tm) -> Vec<BlankId> {
        if !self.terms.hole(t) || !self.outgrows(t) {
            return Vec::new();
        }
        let (mut order, mut places) = (Vec::new(), Map::default());
        self.count_places(t, &mut Set::default(), &mut places, &mut order);
        order.retain(|id| places[id].0 > 1 && self.cost_of_solution(*id) >= LARGE.into());
        order
    }

    /// Solved blanks, each with a level of its context for which some place gives no term: directly, or since the solution that holds
    /// the blank is put at such a place.
    /// `u32::MAX`: any level.
    pub fn short_somewhere(&mut self) -> Vec<(BlankId, u32)> {
        let (mut all, mut work) = (Set::default(), self.blanks.short.sorted());
        let mut nodes = Map::default();
        while let Some((id, l)) = work.pop() {
            let home = self.row(id).cx.depth;
            if self.solution(id).is_none() || (home..u32::MAX).contains(&l) || !all.insert((id, l))
            {
                continue;
            }
            if !nodes.contains_key(&id) {
                let t = self.bare(id).text();
                nodes.insert(id, self.nodes_in(t));
            }
            for &(node, inner, under) in &nodes[&id] {
                self.meter.walk(1);
                let Some(x) = under.filter(|_| l < home).map(|under| home + under - 1 - l) else {
                    work.push((inner, u32::MAX));
                    continue;
                };
                let place = self.place(node);
                let given = place
                    .terms()
                    .filter(|it| self.terms.mentions(it.1, x, x + 1));
                work.extend(given.map(|it| (inner, it.0)));
                work.extend((l < place.shared).then_some((inner, l)));
            }
        }
