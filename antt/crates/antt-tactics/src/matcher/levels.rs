













                    known.extend(it.or_else(|| lowered(tc.m, met, n)).map(|it| (x, it)));
                    known.extend(Vec::from_iter(open.iter().filter_map(each)));
                    let (own, least) = (tc.m.level_param(p), tc.m.solved_level(least));
                    let each = |&(x, n)| Some((x, lowered(tc.m, met, n)?));
                    let it = tc.proposed(&distinct, levels, &known, x);
                    self.vars.levels.contains(&p) && tc.m.level_max(own, least) == l
                [(x, n)] if !several => {
                _ => &[],
                _ => {}
                _ if several => {
                continue;
                left.retain(|&it| it != p);
                let it = self.level_with(join, &with);
                let l = level_with(m, l, levels);
                let with_its_bound = |&&(p, least): &&(u32, Level)| {
                n = n.max(terms.level_constant(to) + k);
                Node::Data(_, _, ls) | Node::Elim(_, _, ls, ..) => terms.levels(ls),
                Node::Def(_, ls) | Node::Record(_, ls) | Node::PathCon(_, ls) => terms.levels(ls),
                Node::Type(ref l) => std::slice::from_ref(l),
                pairs.extend(terms.level_pairs(to).map(|(q, j)| (q, j + k)));
                return Some(m.out().mk(Node::Type(l)));
                return Some(t);
                self.b.joins.push((l, met));
                self.b.levels.push((p, met));
                self.m.solved_level(it) == met
                tc.m.holds_beside(size_of::<(Level, Level)>());
                tc.pattern_bounds.iter().find(with_its_bound).map(|it| it.0)
                true
                |it: &(u32, u64)| levels.contains(&it.0) && known.iter().all(|k| k.0 != it.0);
                }
                }
                };
            .iter()
            .map(|&(l, t)| (tc.m.solved_level(l), tc.m.solved_level(t))),
            false
            for (p, _) in own.iter().filter_map(|&l| terms.atom(l)) {
            if !tried.insert((join, met, known.len())) {
            if has_none(m, t) {
            let open =
            let open = Vec::from_iter(terms.level_pairs(join).filter(open));
            let own = m.levels(&own);
            let own = m.terms.levels(m.terms.levels_at(t)?);
            let own = match node {
            let own = Vec::from_iter(own.iter().map(|&l| level_with(m, l, levels)));
            let with = [known, &[(x, value)], &others].concat();
            match open[..] {
            naming.iter().all(|&&(join, met)| {
            None => pairs.push((p, k)),
            None => {
            None => {
            return known;
            return t;
            return true;
            return true;
            return true;
            return true;
            return Vec::new();
            Some(&(_, old)) => tc.m.solved_level(old) == met,
            Some(&(_, to)) => {
            Some((p, offset)) => (offset == 0).then_some(p),
            Some(m.at_levels(t, own))
            }
            }
            }
            }
            }
            }
            }
            } else if let Node::Type(l) = m.node(t) {
            })
            };
        &mut self,
        &self,
        (levels.iter()).all(|&p| self.levels.iter().any(|it| it.0 == p))
        (ours.iter().zip(its)).all(|(&l, &k)| self.level(tc, l, k))
        antt_values::data::any_node(terms, t, &mut Default::default(), |node| {
        besides: &[(u32, Level)],
        cx: Cx,
        for &(join, met) in &joins {
        if !(terms.level_pairs(l)).any(|it| self.vars.levels.contains(&it.0)) {
        if levels.is_empty() || has_none(self.m, t) {
        if missing.is_empty() || self.joins.is_empty() {
        if self.vars.levels.is_empty() {
        if self.vars.levels.is_empty() {
        in_joins(tc, &self.joins, &joined, known, false)
        joins
        joins: &[(Level, Level)],
        known: &[(u32, Level)],
        left
        let ([l, met], terms) = ([l, met].map(|it| tc.m.solved_level(it)), tc.m.terms);
        let (terms, mut left) = (self.m.terms, levels.to_vec());
        let (terms, zero) = (self.m.terms, self.m.level_nat(0));
        let [ours, its] = [p, t].map(|it| tc.m.terms.levels(Lenv::of(tc.m.part(it, 0)).levels()));
        let alone = match terms.atom(l) {
        let has_none = |m: &Machine, t| m.terms.flags(t) & LEVEL == 0 && !m.terms.hole(t);
        let joined = tc.only_in_joins(cx, whole, &missing);
        let known = [&self.levels, besides].concat();
        let missing = Vec::from_iter(levels.iter().copied().filter(missing));
        let missing = |p: &u32| known.iter().all(|it| it.0 != *p);
        let mut values = vec![zero];
        let naming = Vec::from_iter(joins.iter().filter(|it| offset(it.0).is_some()));
        let offset = |l| Some(terms.level_pairs(l).find(|it| it.0 == x)?.1);
        let others = Vec::from_iter(levels.iter().map(|&p| (p, zero)));
        let Some(p) = alone else {
        let Some(Some(t)) = self.within(TO_WRITE, |tc| tc.reading(cx, whole)) else {
        level_with(self.m, l, levels)
        levels: &[u32],
        levels: &[u32],
        match levels.iter().find(|it| it.0 == p) {
        match self.b.levels.iter().find(|it| it.0 == p) {
        self.kept.looks += 1;
        self.m.rewrite(t, &mut |m, t, _| {
        tc: &mut Tc,
        values.extend((naming.iter()).filter_map(|it| lowered(self.m, it.1, offset(it.0)?)));
        values.into_iter().find(|&value| {
        whole: Val,
        x: u32,
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        });
        };
        };
        };
    ) -> Option<Level> {
    ) -> Vec<(u32, Level)> {
    );
    // (a long value meets one join many times)
    /// ([`in_joins`], one unknown a join) for those that the lemma's type `whole` names in joins only ([`Tc::only_in_joins`]).
    /// a join is kept, since it may be all that tells a parameter.
    /// A parameter that is sought, bare or joined with its own bound, is the level that it meets, each time. Any other level fits unread;
    /// Of two references or declared constants.
    /// Substitution in a level.
    /// Substitution of levels in a term; the parameters may be level blanks.
    /// The first value for `x` at which each join that names it equals the level that it met, with 0 for the other unknowns.
    /// The level notes followed by `besides`. If some of `levels` are still missing and joins were met, proposals are added
    /// Those of `levels` that the written type never names bare or with an offset alone; none if it takes more than 2,000 steps to write.
    /// Whether every one of these levels has a note.
    fn proposed(
    for (p, k) in terms.level_pairs(l) {
    for _ in 0..PASSES {
    joins: &[(Level, Level)],
    known
    let (mut n, mut pairs) = (terms.level_constant(l), Vec::new());
    let (mut seen, mut tried) = (Set::default(), Set::default());
    let constant = m.terms.level_constant(t).checked_sub(n)?;
    let distinct = Vec::from_iter(joins.iter().copied().filter(|&it| seen.insert(it)));
    let joins = Vec::from_iter(
    let pairs = m.terms.level_pairs(t);
    let pairs = pairs.filter_map(|(p, k)| Some((p, k.checked_sub(n)?)));
    let terms = m.terms;
    let terms = tc.m.terms;
    levels: &[u32],
    m.level(n, pairs)
    mut known: Vec<(u32, Level)>,
    pub fn has_each_of(&self, levels: &[u32]) -> bool {
    pub fn level(&mut self, tc: &mut Tc, l: Level, met: Level) -> bool {
    pub fn level_with(&mut self, l: Level, levels: &[(u32, Level)]) -> Level {
    pub fn levels(&mut self, tc: &mut Tc, p: Val, t: Val) -> bool {
    pub fn levels_at_last(
    pub fn only_in_joins(&mut self, cx: Cx, whole: Val, levels: &[u32]) -> Vec<u32> {
    pub fn with_levels(&mut self, t: Tm, levels: &[(u32, Level)]) -> Tm {
    several: bool,
    Some(m.level(constant, pairs.collect()))
    tc: &mut Tc,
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
) -> Vec<(u32, Level)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Levels: those of a pattern held against the place's, substitution, and proposals for those that stand in joins alone.
/// `known` followed by proposals for those of `levels` that have no entry there. Each of `joins` is a pattern level with the level that it met.
/// For the one unknown `x` of a join, in which it stands as `x + n` and which met `t`: the first of 0 and the differences of all joins that
/// name `x` at which these come out right, else `t - n`. `several`: each unknown of a join gets `t - n` outright.
/// The greatest level that comes to no more than `t` when it is raised by `n`; none, if even 0 comes to more.
/// The passes over the joins: a proposal may leave a single unknown in a further join.
/// The steps in which a lemma's type has to be written.
const PASSES: u32 = 3;
const TO_WRITE: u64 = 2_000;
fn level_with(m: &mut Machine, l: Level, levels: &[(u32, Level)]) -> Level {
fn lowered(m: &mut Machine, t: Level, n: u64) -> Option<Level> {
impl Binds {
impl Fit<'_> {
impl Tc<'_, '_> {
pub fn in_joins(
use antt_values::{Cx, LEVEL, Lenv, Level, Machine, Node, Set, Tm, Val};
use crate::tc::Tc;
use super::Binds;
use super::fit::Fit;
}
}
}
}
}
}
