// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of a round's line, and the places that are left alone if it fails.

use super::places::{Again, Over, Walked};
use super::rounds::{Fired, Refused, may_name};
use super::{add_new, once};
use crate::no::{Part, Res};
use crate::rules::Rules;
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Cx, Machine, Map, Node, Set, Tm, Val};

/// Of a group of so many places at most, each is left out in turn.
const FEW: usize = 8;
/// The steps that it may take to walk a line with its places apart, for each node of its tree.
const FOR_A_NODE: u64 = 8;

/// The path `proof` at the round's dimension. A number that goes with it tells the place from all others.
pub(super) fn put(tc: &mut Tc, proof: Tm, dimension: Tm, number: Option<usize>) -> Tm {
    let it = tc.mk(Node::ExtApp(proof, &[dimension]));
    let number = number.map(|k| tc.m.nat_node(k as u64));
    number.map_or(it, |k| tc.mk(Node::Both(it, k)))
}

/// The part of a line without the numbers of places. No redex is contracted.
fn unnumbered(m: &mut Machine, it @ (t, under): (Tm, u32), done: &mut Map<(Tm, u32), Tm>) -> Tm {
    match m.node(t) {
        Node::Var(_) | Node::Blank(_) => return t,
        _ if !may_name(m, t, under) => return t,
        Node::Both(place, _) => return place,
        _ => {}
    }
    if let Some(&known) = done.get(&it) {
        return known;
    }
    m.deeper();
    let kids = m.terms.kids(t);
    let kids = Vec::from_iter(kids.map(|it| unnumbered(m, (it.0, under + it.1), done)));
    let new = m.out().remake(t, &kids);
    done.insert(it, new);
    new
}

impl Walked {
    /// Whether the line is a type. A written record that is projected tells no type, so such a line is taken with its redexes contracted,
    /// if each of these records stands at another place too, and all that stands twice has the type of its place.
    fn is_typed(&mut self, tc: &mut Tc, line: Cx) -> bool {
        if tc.sort(line, self.body).is_ok() {
            return true;
        }
        let (round, m) = (&self.round, &*tc.m);
        let record = |&t: &Tm| matches!(m.node(t), Node::Rec(..));
        let alone = |t: &Tm| record(t) && round.shared.iter().all(|it| it.1 != *t);
        if !round.waited_on.any(record) || round.waited_on.any(alone) {
            return false;
        }
        let contracted = |tc: &mut Tc, cx: Cx, t| {
            let stays = |m: &Machine, t, under| !may_name(m, t, cx.depth - line.depth + under);
            (tc.m).rewrite(t, &mut |m, t, under| stays(m, t, under).then_some(t))
        };
        let mut seen = Set::default();
        let mut all = (round.shared.iter()).filter(|it| seen.insert((it.1, it.0.depth)));
        let fits = |&(cx, t, ty): &(Cx, Tm, Val)| {
            let t = contracted(tc, cx, t);
            match ty {
                Val::NONE => tc.sort(cx, t).is_ok(),
                _ => tc.check(cx, t, ty).is_ok(),
            }
        };
        if !all.all(fits) {
            return false;
        }
        let body = contracted(tc, line, self.body);
        let is = tc.sort(line, body).is_ok();
        self.body = if is { body } else { self.body };
        is
    }

    /// Whether a part that has not changed states a type, which the round may have moved.
    fn states_a_type(&self, tc: &mut Tc) -> bool {
        let mut seen = Set::from_iter(self.fired.iter().map(|it| it.put));
        let (terms, mut todo) = (tc.m.terms, vec![self.body]);
        while let Some(t) = todo.pop() {
            if terms.loose(t) > 0 && seen.insert(t) {
                tc.m.meter.tick(1);
                match terms.node(t) {
                    Node::Let(..) | Node::The(..) => return true,
                    Node::Coe(_) | Node::TCoe(..) | Node::HCom(..) => return true,
                    _ => todo.extend(terms.children(t)),
                }
            }
        }
        false
    }

    /// Takes the numbers out of the line, if there are any, and gives the choice that keeps the places apart.
    fn unnumber(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
        let numbered = |it: &Fired| matches!(tc.m.node(it.put), Node::Both(..));
        let all = (self.fired.iter().any(numbered)).then(|| self.choice(tc, line))?;
        if self.round.places != self.fired.len() as u64 {
            // (a place that is used again under more binders still has its number)
            self.body = unnumbered(tc.m, (self.body, 0), &mut Map::default());
        }
        all
    }

    /// The choice in which all places move. Their numbers are taken out of the line.
    fn choice(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
        let (n, mut laid) = (self.fired.len(), Map::default());
        let at = |it: &Fired| (it.put, it.at.cx.depth - line.depth);
        laid.extend(self.fired.iter().map(at).zip((0..n).map(Some)));
        let mut all = Choice {
            parts: Vec::new(),
            whole: 0,
            at_start: Vec::new(),
            moves: vec![true; n],
            changed: Vec::new(),
        };
        for (k, it) in self.fired.iter_mut().enumerate() {
            if let Node::Both(place, _) = tc.m.node(it.put) {
                if self.round.waited_on.contains(&it.put) {
                    self.round.waited_on.insert(place);
                }
                it.put = place;
            }
            all.parts.push(Above {
                places: (k, k),
                text: it.put,
                kids: Vec::new(),
                now: it.put,
            });
        }
        all.whole = all.lay(tc.m, (self.body, 0), &mut laid)?;
        self.body = all.parts[all.whole].now;
        Some(all)
    }
}

/// A part of a line that holds places.
struct Above {
    /// the least and the greatest of their numbers
    places: (usize, usize),
    /// its text, with the parts among its children; a place has none
    text: Tm,
    kids: Vec<Option<usize>>,
    /// as it was written last
    now: Tm,
}

/// Which places of a line move. To change the choice writes anew only what lies above the places that change.
struct Choice {
    /// the places first
    parts: Vec<Above>,
    whole: usize,
    /// of each place: the term for it at the start of the line, and whether it moves
    at_start: Vec<Tm>,
    moves: Vec<bool>,
    /// since the line was written
    changed: Vec<usize>,
}

impl Choice {
    fn lay(
        &mut self,
        m: &mut Machine,
        it @ (t, under): (Tm, u32),
        laid: &mut Map<(Tm, u32), Option<usize>>,
    ) -> Option<usize> {
        (may_name(m, t, under) && !matches!(m.node(t), Node::Blank(_))).then_some(())?;
        if let Some(&known) = laid.get(&it) {
            return known;
        }
        m.deeper();
        let kids = m.terms.kids(t);
        let kids = Vec::from_iter(kids.map(|it| self.lay(m, (it.0, under + it.1), laid)));
        let places = kids.iter().flatten().map(|&k| self.parts[k].places);
        let places = places.reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)));
        let at = places.map(|places| {
            let now = self.over(m, t, &kids);
            self.parts.push(Above {
                places,
                text: t,
                kids,
                now,
            });
            self.parts.len() - 1
        });
        laid.insert(it, at);
        at
    }

    fn over(&self, m: &mut Machine, text: Tm, kids: &[Option<usize>]) -> Tm {
        let now = |(&t, kid): (_, &Option<usize>)| kid.map_or(t, |k| self.parts[k].now);
        let kids = Vec::from_iter(m.terms.children(text).iter().zip(kids).map(now));
        m.out().remake(text, &kids)
    }

    fn set(&mut self, k: usize, moves: bool) {
        if std::mem::replace(&mut self.moves[k], moves) != moves {
            self.changed.push(k);
        }
    }

