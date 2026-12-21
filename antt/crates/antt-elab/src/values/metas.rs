// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A metavariable is a variable from the level [`METAS`] on. One that is solved stays folded in values, as a definition does, until it is read through.

use super::read::{METAS, Reader, Whnf};
use crate::hash::Map;
use antt_terms::syntax::{MetaId, TmId};
use antt_values::{self as new, Lenv, Puts, Reach, Scope, Tag, Val, View};

struct Meta {
    id: MetaId,
    variable: Val,
    solution: Option<TmId>,
    /// its value, with other solutions folded and with all put in; `NONE` until it is asked for
    values: [Val; 2],
}

#[derive(Default)]
pub(super) struct Metas {
    all: Vec<Meta>,
    by_id: Map<MetaId, usize>,
    solved: usize,
    open_levels: Option<u32>,
    /// until the next solution: what a call came to, and all solutions as one substitution
    through: Map<Val, Whnf>,
    puts: Option<(Puts, Reach)>,
}

impl Metas {
    pub(super) fn any_is_solved(&self) -> bool {
        self.solved > 0
    }
}

const CLOSED: Scope = Scope::empty(Lenv::NONE);

impl Reader<'_, '_> {
    fn number(&mut self, id: MetaId, ty: Val) -> usize {
        let all = &mut self.metas.all;
        *self.metas.by_id.entry(id).or_insert_with(|| {
            let variable = self.m.var(METAS as usize + all.len(), ty);
            let (solution, values) = (None, [Val::NONE; 2]);
            all.push(Meta {
                id,
                variable,
                solution,
                values,
            });
            all.len() - 1
        })
    }

    /// Its type, a closed term. It is to be told before the first mention, which else finds none.
    pub(crate) fn declare(&mut self, id: MetaId, ty: TmId) {
        let ty = self.thunk(CLOSED, ty);
        self.number(id, ty);
    }

    /// Its solution, a closed term.
    pub(crate) fn solve(&mut self, id: MetaId, solution: TmId) {
        let k = self.number(id, Val::NONE);
        let metas = &mut self.metas;
        if metas.puts.take().is_some() {
            metas.all.iter_mut().for_each(|it| it.values[1] = Val::NONE);
        }
        metas.through.clear();
        metas.solved += 1;
        (metas.all[k].solution, metas.all[k].values) = (Some(solution), [Val::NONE; 2]);
    }

    pub(crate) fn meta(&mut self, id: MetaId) -> Val {
        let k = self.number(id, Val::NONE);
        self.metas.all[k].variable
    }

    pub(crate) fn meta_at(&self, level: u32) -> Option<MetaId> {
        Some(self.metas.all.get(level.checked_sub(METAS)? as usize)?.id)
    }

    /// What stands for it: `full`: its solution with all others put in, if it has one.
    pub(super) fn meta_as(&mut self, id: MetaId, full: bool) -> Val {
        let solution = full.then(|| self.solution(id, true)).flatten();
        solution.unwrap_or_else(|| self.meta(id))
    }

    fn solution(&mut self, id: MetaId, full: bool) -> Option<Val> {
        let k = *self.metas.by_id.get(&id)?;
        let (t, way) = (self.metas.all[k].solution?, usize::from(full));
        if self.metas.all[k].values[way] == Val::NONE {
            self.m.deeper();
            let (t, more) = self.taken(t, full);
            self.metas.all[k].values[way] = self.m.later_with(CLOSED, &more, t);
        }
        Some(self.metas.all[k].values[way])
    }

    /// The metavariable, solved or not, on which the frames of a stuck value stand.
    pub(crate) fn meta_at_the_head(&mut self, v: Val) -> Option<MetaId> {
        let head = (v.stuck() && !self.metas.all.is_empty()).then(|| self.m.stuck_head(v))?;
        match self.m.view(head) {
            View::Var(level) => self.meta_at(level),
            _ => None,
        }
    }

    /// The levels from this one on are metavariables.
    pub(crate) fn levels_are_open_from(&mut self, first: u32) {
        self.metas.open_levels = Some(first);
    }

    /// Of a universe or a constant.
    pub(crate) fn has_an_open_level(&mut self, v: Val) -> bool {
        let head = if v.neutral() { self.spine(v).head } else { v };
        let levels = match self.m.view(head) {
            View::Type(l) => vec![l],
            View::Data(_, _, lv, _)
            | View::Record(_, lv, _)
            | View::Rigid(_, lv, _)
            | View::Call(_, lv, _) => self.m.terms.levels(lv.levels()).to_vec(),
            _ => return false,
        };
        let open = |(p, _)| self.metas.open_levels.is_some_and(|first| p >= first);
        levels
            .into_iter()
            .any(|l| self.m.terms.level_pairs(l).any(open))
    }

    /// The open metavariable on which a head form is stuck. `seen`: of the arguments of native operations, what keeps each from being a literal, if anything can make it one.
    pub(crate) fn blocker(
        &mut self,
        v: Val,
        seen: &mut Map<Val, Option<Option<MetaId>>>,
    ) -> Option<MetaId> {
        use new::Kind::*;
        (v.stuck() && !self.metas.all.is_empty()).then_some(())?;
        self.step();
        let s = self.spine(v);
        let p = self.m.parts(s.head);
        let on = match self.m.kind(s.head) {
            Var => return self.meta_at(self.m.aux(s.head)),
            Rigid if self.m.is_op(new::DefId(self.m.aux(s.head))) => {
                let mut all = s.frames.iter().map_while(super::read::Frame::argument);
                return all.try_fold(None, |waits, x| Some(waits.or(self.but_for(x, seen)?)))?;
            }
            OutS | VProj | Cap => p.get(0),
            StuckTCoe => p.get(3),
            StuckCoe => {
                let i = Val::dim(self.m.fresh_for(s.head));
                let line = self.m.app(p.get(2), i);
