// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Summaries of values, by which callers pass over what cannot fit.

use super::{Ends, Frame, Heads, Last, Spine, Var, Way};
use crate::tc::Tc;
use antt_values::{DefId, Kind, Machine, Map, Name, Node, Set, Tag, Tm, Val, View};
use std::collections::VecDeque;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    /// whether a definition's body holds a text
    written: Map<(DefId, Tm), bool>,
}

/// The calls at the head of a value past which [`Tc::heads_within`] gives up.
const CALLS: usize = 8;
/// The pairs of nodes that are compared in a pair of cases.
const NODES: u32 = 64;

/// The definitions through which a value has unfolded, by their number from the last on.
type Through<'x> = &'x dyn Fn(&Tc, usize) -> Option<DefId>;

impl Heads {
    /// Of a pattern: whether the place has a fitting number of arguments. It has if the head forms end in as many applications, if the pattern
    /// ends in fewer and is a variable, bare or projected, or if both pass through a call of one definition with as many frames.
    pub fn as_many_arguments(&self, place: &Heads) -> bool {
        let (ours, its) = (self.arguments.1, place.arguments.1);
        let its_calls = place.defs.iter().zip(&place.arguments.0);
        ours == its
            || ours < its && matches!(self.last, Last::Any | Last::UnderAProjection)
            || (self.defs.iter().zip(&self.arguments.0))
                .any(|call| its_calls.clone().any(|it| it == call))
    }

    /// Of a pattern whose variable is eliminated: whether a late fit at the place has a chance. It pairs the outermost eliminators,
    /// so these have to stand under as many frames, and their cases have to look alike. It computes nothing.
    pub fn may_fit_late(&self, tc: &mut Tc, place: &Heads) -> bool {
        match (self.last_eliminator, place.last_eliminator) {
            (Some(ours), Some(its))
                if self.last == Last::Eliminated && self.under == place.under =>
            {
                let (from, to) = (
                    |_: &Tc, k| self.defs.iter().nth_back(k).copied(),
                    |_: &Tc, k| place.defs.iter().nth_back(k).copied(),
                );
                tc.of_one_code((ours, &from), (its, &to))
            }
            _ => false,
        }
    }
}

/// Whether the head forms of a pattern and a place may fit in a plain first reading. Calls on the way there are not looked at, nor is η at
/// functions: a λ and a stuck function give false.
pub fn lasts_may_fit(p: Last, t: Last) -> bool {
    use Last::*;
    match (p, t) {
        (Any, _) | (_, Any) => true,
        (NoPattern | Eliminated, _) => false,
        (UnderAProjection, _) => matches!(t, Var(_) | Rigid(_, true)),
        (Con(_), Lit) | (Rec, Var(_) | Blank(_) | Rigid(..) | Unstable) => true,
        _ => p == t,
    }
}

impl Ends {
    /// The labels of the run of projections at the end of the frames, innermost first.
    pub fn last_fields(frames: &[Frame]) -> Vec<Name> {
        let label = |it: &Frame| match *it {
            Frame::Proj(f) => Some(f),
            _ => None,
        };
        let mut all = Vec::from_iter(frames.iter().rev().map_while(label));
        all.reverse();
        all
    }
}

impl Tc<'_, '_> {
    /// Of a pattern, if `vars` is given; else of a place. It follows the way to its end.
    pub fn heads(&mut self, vars: Option<&[Var]>, v: Val) -> Heads {
        let way = self.way(v, usize::MAX);
        self.heads_along(vars, &way)
    }

    /// The same; `None` if the way has more than 8 calls.
    pub fn heads_within(&mut self, vars: Option<&[Var]>, v: Val) -> Option<Heads> {
        let way = self.way(v, CALLS + 1);
        (way.calls.len() <= CALLS).then(|| self.heads_along(vars, &way))
    }

    /// The variable on which a spine stands, and its frames but for the variable's own arguments.
    fn on_a_variable<'s>(&self, vars: &[Var], s: &'s Spine) -> Option<(Var, &'s [Frame])> {
        let key = self.key_of(s.head)?;
        let var = *vars.iter().find(|it| it.key == key)?;
        Some((var, s.frames.get(var.own as usize..)?))
    }

    fn heads_along(&mut self, vars: Option<&[Var]>, way: &Way) -> Heads {
        let end = way.end.expect("the end of a way");
        let (mut defs, mut counts, mut seen) = (Vec::new(), Vec::new(), Set::default());
        let spine = self.spine(end).filter(|_| self.is_stuck(end));
        let frames = spine.as_ref().map_or(&[][..], |it| &it.frames);
        let rigid = (spine.iter()).filter(|it| self.m.kind(it.head) == Kind::Rigid);
        let calls = (0..way.calls.len()).map(|k| way.name(self, k));
        for (d, n) in calls.chain(rigid.map(|it| (self.m.aux(it.head), frames.len()))) {
            if seen.insert(d) {
                defs.push(DefId(d));
                counts.push(n as u32);
            }
        }
        let eliminator = (frames.iter().rev().zip(0..)).find_map(|it| match it {
            (&Frame::Elim(e), after) => Some((e, after)),
            _ => None,
        });
        let applied = |it: &&Frame| matches!(it, Frame::App(_));
        Heads {
            defs,
            last: self.last_form(vars, end, spine.as_ref()),
            under: eliminator.map(|(e, after)| (self.eliminator(e), after)),
            last_eliminator: eliminator.map(|it| it.0),
            arguments: (counts, frames.iter().rev().take_while(applied).count()),
        }
    }

    fn last_form(&mut self, vars: Option<&[Var]>, end: Val, spine: Option<&Spine>) -> Last {
        let Some(s) = spine else {
            return match self.m.view(end) {
                View::Con(c, _) => Last::Con(c),
                _ if Machine::is_literal(end) => Last::Lit,
                View::Rec(..) => Last::Rec,
                _ => Last::Shape(self.shape(end)),
            };
        };
        if let Some((_, frames)) = vars.and_then(|vars| self.on_a_variable(vars, s)) {
