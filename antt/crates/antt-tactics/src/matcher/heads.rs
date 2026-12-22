


















                            .children(t)
                            .filter(|&&it| seen.insert(it)),
                            .iter()
                            .terms
                        self.m
                    && matches!(terms.node(b), Node::Con(..))
                    );
                    Node::RecTy(..) | Node::Ext(..) | Node::ExtLam(_)
                    self.m.meter.tick(1);
                    terms.node(t),
                    work.extend(
                    |_: &Tc, k| place.defs.iter().nth_back(k).copied(),
                    |_: &Tc, k| self.defs.iter().nth_back(k).copied(),
                    || on.and_then(|it| terms.var(it)).is_some_and(|x| x >= under)
                && !matches!(
                )
                );
                .any(|call| its_calls.clone().any(|it| it == call))
                .expect("an end");
                .find(|&k| defs(self, k) != Some(d))
                _ => Last::Shape(self.shape(end)),
                _ if Machine::is_literal(end) => Last::Lit,
                break;
                continue;
                counts.push(n as u32);
                defs.push(DefId(d));
                if self.last == Last::Eliminated && self.under == place.under =>
                it => break it.is_some(),
                let (from, to) = (
                let on = std::iter::successors(Some(t), |&it| terms.eliminated(it)).last();
                matches!(terms.node(a), Node::Nat(_) | Node::Big(_))
                matches!(terms.node(t), Node::Var(_) | Node::Let(..))
                None => Last::Any,
                return Ends::Anything;
                return false;
                Some(_) => Last::NoPattern,
                Some(Frame::Elim(_)) => Last::Eliminated,
                Some(Frame::Proj(_)) => Last::UnderAProjection,
                Some(t) if t != text => {
                tc.of_one_code((ours, &from), (its, &to))
                View::Con(c, _) => Last::Con(c),
                View::Rec(..) => Last::Rec,
                }
            !terms.children(t).is_empty()
            && (!apart || self.matcher.last_try.asked())
            (&Frame::Elim(e), after) => Some((e, after)),
            (Some(ours), Some(its))
            _ => false,
            _ => Last::Unstable,
            _ => None,
            _ => None,
            _ if vars.is_none() && self.undetermined(end) => Last::Any,
            apart.is_some_and(|(d, e)| !(self.locals.contains(&d) && self.locals.contains(&e)));
            arguments: (counts, frames.iter().rev().take_while(applied).count()),
            defs,
            Frame::Proj(f) => Some(f),
            home = defs(self, k);
            if !self.same_node(x, y) {
            if open(x) || open(y) || numeral(x, y) || numeral(y, x) {
            if seen.insert(d) {
            k = (k + 1..)
            last: self.last_form(vars, end, spine.as_ref()),
            last_eliminator: eliminator.map(|it| it.0),
            let (fields, frames) = (Vec::new(), None);
            let numeral = |a, b| {
            let open = |t: Tm| {
            let shared = self.m.parts(cases).from(2).iter();
            let Some((x, y, under)) = work.pop_front() else {
            let text = |v| (self.m.kind_of(v)?.is_closure()).then(|| self.m.text_in(v));
            match work.pop() {
            None => (Ends::last_fields(&s.frames), Some(s.frames.len() as u32)),
            return (None, shared.map(|v| text(v).filter(tells)).collect());
            return Ends::Anything;
            return Ends::Fields { fields, frames };
            return false;
            return known;
            return match frames.first() {
            return match self.m.view(end) {
            Some((_, own)) => (Ends::last_fields(own), None),
            Some((_, own)) if own.iter().all(|it| matches!(it, Frame::Proj(_))) => {
            under: eliminator.map(|(e, after)| (self.eliminator(e), after)),
            View::Blank(id, _) => Last::Blank(id),
            View::Rigid(d, ..) => Last::Rigid(d, self.is_sealed(d)),
            View::Var(l) => Last::Var(l),
            work.extend((terms.kids(x).zip(terms.kids(y))).map(|(a, b)| (a.0, b.0, under + a.1)));
            {
            || (self.defs.iter().zip(&self.arguments.0))
            || ours < its && matches!(self.last, Last::Any | Last::UnderAProjection)
            }
            }
            }
            }
            }
            }
            };
            };
            };
            };
            };
        (Any, _) | (_, Any) => true,
        (Con(_), Lit) | (Rec, Var(_) | Blank(_) | Rigid(..) | Unstable) => true,
        (home, shared.map(|&t| Some(t).filter(tells)).collect())
        (NoPattern | Eliminated, _) => false,
        (UnderAProjection, _) => matches!(t, Var(_) | Rigid(_, true)),
        (way.calls.len() <= CALLS).then(|| self.heads_along(vars, &way))
        _ => p == t,
        all
        all.reverse();
        Ends::Fields { fields, frames }
        for (d, n) in calls.chain(rigid.map(|it| (self.m.aux(it.head), frames.len()))) {
        for _ in 0..NODES {
        found
        Heads {
        if let Some(&known) = self.matcher.heads.written.get(&(d, text)) {
        if let Some((_, frames)) = vars.and_then(|vars| self.on_a_variable(vars, s)) {
        if p.tag() == Tag::Rec {
        if self.eliminator(ours.0) != self.eliminator(its.0) {
        if self.m.kind(cases) != Kind::Cases {
        let (cases, terms) = (self.m.cases_as_written(cases), self.m.terms);
        let (fields, frames) = match self.on_a_variable(vars, &s) {
        let (mut defs, mut counts, mut seen) = (Vec::new(), Vec::new(), Set::default());
        let (mut home, mut k) = (defs(self, 0), 0);
        let (mut work, mut seen) = (Vec::from_iter(body), Set::default());
        let (ours, its) = (self.arguments.1, place.arguments.1);
        let [(d, xs), (e, ys)] = [ours, its].map(|(frame, defs)| self.code_of(frame, defs));
        let apart =
        let apart = d.zip(e).filter(|(d, e)| binds && d != e);
        let applied = |it: &&Frame| matches!(it, Frame::App(_));
        let binds = pairs.clone().any(|(x, y)| is_a_lambda(x) && is_a_lambda(y));
        let body = self.m.body_text(d, self.cx.held());
        let calls = (0..way.calls.len()).map(|k| way.name(self, k));
        let cases = self.m.open(self.m.part(frame, 1));
        let eliminator = (frames.iter().rev().zip(0..)).find_map(|it| match it {
        let end = way.end.expect("the end of a way");
        let found = loop {
        let frames = spine.as_ref().map_or(&[][..], |it| &it.frames);
        let is_a_lambda = |t| self.m.terms.lams(t).0 > 0;
        let its_calls = place.defs.iter().zip(&place.arguments.0);
        let key = self.key_of(s.head)?;
        let label = |it: &Frame| match *it {
        let mut all = Vec::from_iter(frames.iter().rev().map_while(label));
        let mut work = VecDeque::from([(x, y, 0)]);
        let p = self.m.force(p);
        let pairs = xs.into_iter().zip(ys).filter_map(|(x, y)| x.zip(y));
        let rigid = (spine.iter()).filter(|it| self.m.kind(it.head) == Kind::Rigid);
        let shared = terms.cases(text).expect("cases").2.iter();
        let Some(s) = self.spine(p).filter(|_| self.is_stuck(p)) else {
        let Some(s) = spine else {
        let spine = self.spine(end).filter(|_| self.is_stuck(end));
        let tells = |&t: &Tm| {
        let terms = self.m.terms;
        let text = self.m.text_in(cases);
        let var = *vars.iter().find(|it| it.key == key)?;
        let way = self.way(v, CALLS + 1);
        let way = self.way(v, usize::MAX);
        match (self.last_eliminator, place.last_eliminator) {
        match self.m.view(s.head) {
        ours == its
        pairs.into_iter().all(|(x, y)| self.agree_at_the_top(x, y))
        self.heads_along(vars, &way)
        self.m.holds_beside(size_of::<(DefId, Tm, bool)>());
        self.matcher.heads.written.insert((d, text), found);
        Some((var, s.frames.get(var.own as usize..)?))
        true
        while let Some(d) = home.filter(|&d| !self.writes(d, text)) {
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
        });
        };
        };
        };
        };
        };
        };
    /// ends in fewer and is a variable, bare or projected, or if both pass through a call of one definition with as many frames.
    /// In which projections a first reading of the pattern may succeed. It goes by the pattern's head form: a record value, or a variable under
    /// Of a pattern whose variable is eliminated: whether a late fit at the place has a chance. It pairs the outermost eliminators,
    /// Of a pattern, if `vars` is given; else of a place. It follows the way to its end.
    /// Of a pattern: whether the place has a fitting number of arguments. It has if the head forms end in as many applications, if the pattern
    /// Of an elimination: the definition in whose body it is written, and the texts of those parameters, motives and methods that tell something.
    /// projections alone, may fit any; what is stuck has to end in the same fields.
    /// so these have to stand under as many frames, and their cases have to look alike. It computes nothing.
    /// The first pairs of nodes, those nearest the top first. What may be a value for an outer variable agrees with anything.
    /// The labels of the run of projections at the end of the frames, innermost first.
    /// The same; `None` if the way has more than 8 calls.
    /// The variable on which a spine stands, and its frames but for the variable's own arguments.
    /// Two definitions may look alike by chance: if their cases bind variables, the answer waits for the last try, unless both are the declaration's own.
    /// whether a definition's body holds a text
    /// Whether the text stands in the definition's body.
    /// Whether two eliminations of one sort may stem from one text, up to values for its outer variables. Each comes with the definitions through
    /// which its value has unfolded. It goes by texts alone, never by which nodes are shared, and computes nothing.
    fn agree_at_the_top(&self, x: Tm, y: Tm) -> bool {
    fn code_of(&mut self, frame: Val, defs: Through) -> (Option<DefId>, Vec<Option<Tm>>) {
    fn heads_along(&mut self, vars: Option<&[Var]>, way: &Way) -> Heads {
    fn last_form(&mut self, vars: Option<&[Var]>, end: Val, spine: Option<&Spine>) -> Last {
    fn on_a_variable<'s>(&self, vars: &[Var], s: &'s Spine) -> Option<(Var, &'s [Frame])> {
    fn writes(&mut self, d: DefId, text: Tm) -> bool {
    match (p, t) {
    pub fn as_many_arguments(&self, place: &Heads) -> bool {
    pub fn ends_of_an_instance(&mut self, vars: &[Var], p: Val) -> Ends {
    pub fn heads(&mut self, vars: Option<&[Var]>, v: Val) -> Heads {
    pub fn heads_within(&mut self, vars: Option<&[Var]>, v: Val) -> Option<Heads> {
    pub fn last_fields(frames: &[Frame]) -> Vec<Name> {
    pub fn may_fit_late(&self, tc: &mut Tc, place: &Heads) -> bool {
    pub(super) fn of_one_code(&mut self, ours: (Val, Through), its: (Val, Through)) -> bool {
    use Last::*;
    written: Map<(DefId, Tm), bool>,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Summaries of values, by which callers pass over what cannot fit.
/// functions: a λ and a stuck function give false.
/// The calls at the head of a value past which [`Tc::heads_within`] gives up.
/// The definitions through which a value has unfolded, by their number from the last on.
/// The pairs of nodes that are compared in a pair of cases.
/// What this file keeps for a call.
/// Whether the head forms of a pattern and a place may fit in a plain first reading. Calls on the way there are not looked at, nor is η at
const CALLS: usize = 8;
const NODES: u32 = 64;
impl Ends {
impl Heads {
impl Tc<'_, '_> {
pub fn lasts_may_fit(p: Last, t: Last) -> bool {
pub(super) struct Kept {
type Through<'x> = &'x dyn Fn(&Tc, usize) -> Option<DefId>;
use antt_values::{DefId, Kind, Machine, Map, Name, Node, Set, Tag, Tm, Val, View};
use crate::tc::Tc;
use std::collections::VecDeque;
use super::{Ends, Frame, Heads, Last, Spine, Var, Way};
}
}
}
}
}
