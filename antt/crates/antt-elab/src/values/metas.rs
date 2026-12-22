























                                let tube = self.head_form(tube);
                                let tube = self.m.app(tube, i);
                                let tube = self.m.subst(p.get(k + 1), s);
                                self.blocker(tube, seen)
                            .find_map(|s| {
                            .into_iter()
                            })
                        Vec::from_iter(self.m.clauses(p.get(k)))
                    .inspect(|&to| puts.add(self.m, variable, to));
                    let i = Val::dim(self.m.fresh_for(s.head));
                    line
                    p.get(3)
                    return (4..p.len()).step_by(2).find_map(|k| {
                    });
                (_, cap) if cap.stuck() => cap,
                (ty, _) if ty.tag() != Tag::Data => ty,
                .iter()
                .try_fold(None, |waits, x| Some(waits.or(self.but_for(x, seen)?))),
                _ => self.solved(v),
                _ => {
                break;
                break;
                break;
                cx
                id,
                if line.tag() == Tag::Data {
                let (mut puts, mut reach) = self.metas.puts.take().expect("just made");
                let cx = self.m.map_cx(cx, new::value::OPEN, put);
                let i = Val::dim(self.m.fresh_for(s.head));
                let line = self.head_form(line);
                let line = self.m.app(p.get(2), i);
                let Meta { id, variable, .. } = self.metas.all[k];
                let mut all = s.frames.iter().map_while(super::read::Frame::argument);
                let put = &mut |m: &mut new::Machine<'_>, v| m.put(v, &mut puts, &mut reach);
                return all.try_fold(None, |waits, x| Some(waits.or(self.but_for(x, seen)?)))?;
                self.metas.puts = Some((puts, reach));
                self.solution(id, true)
                self.solved(Val::NONE);
                solution,
                Tag::Var => self.through_solutions(v).v,
                values,
                variable,
                w = known;
                }
                }
                } else {
            (puts, Reach::default())
            .any(|l| self.m.terms.level_pairs(l).any(open))
            .filter(|id| self.metas.solved > 0 && !kept.contains(id))?;
            .into_iter()
            .meta_at_the_head(v)
            // (a form of the cube or an operation may wait for one anywhere in it)
            // (a proof field)
            0 => cx,
            _ => None,
            _ => return false,
            _ => return None,
            _ => self.blocker(w, seen).map(Some),
            _ => {
            _ if new::Machine::is_literal(w) => Some(None),
            all.len() - 1
            all.push(Meta {
            cx = self.m.define(cx, ty, v);
            for k in 0..self.metas.all.len() {
            if let Some(&known) = self.metas.through.get(&w.v).filter(|_| kept.is_empty()) {
            if next == v {
            let (solution, values) = (None, [Val::NONE; 2]);
            let (t, more) = self.taken(t, full);
            let (ty, v) = (self.solved(self.m.part(x, 0)), self.solved(x));
            let head = self.m.stuck_head(v);
            let mut puts = Puts::default();
            let next = match head.tag() {
            let Some(next) = self.by_its_solution(w.v, kept) else {
            let variable = self.m.var(METAS as usize + all.len(), ty);
            metas.all.iter_mut().for_each(|it| it.values[1] = Val::NONE);
            OutS | VProj | Cap => p.get(0),
            return known;
            return Some(solution);
            return v;
            Rigid if self.m.is_op(new::DefId(self.m.aux(s.head))) => {
            self.m.deeper();
            self.metas.all[k].values[way] = self.m.later_with(CLOSED, &more, t);
            self.metas.through.insert(first.v, w);
            self.step();
            StuckCoe => {
            StuckHCom => match (self.head_form(p.get(2)), self.head_form(p.get(3))) {
            StuckTCoe => p.get(3),
            v = self.m.force(next);
            Var => return self.meta_at(self.m.aux(s.head)),
            View::Con(_, fields) => fields
            View::Data(_, _, lv, _)
            View::Rec(..) => Some(None),
            View::Type(l) => vec![l],
            View::Var(level) => self.meta_at(level),
            w = self.force(next);
            | View::Call(_, lv, _) => self.m.terms.levels(lv.levels()).to_vec(),
            | View::Record(_, lv, _)
            | View::Rigid(_, lv, _)
            }
            }
            }
            }
            }
            }
            });
            },
            };
            };
        &mut self,
        &mut self,
        (cx, t)
        (metas.all[k].solution, metas.all[k].values) = (Some(solution), [Val::NONE; 2]);
        (v.stuck() && !self.metas.all.is_empty()).then_some(())?;
        *self.metas.by_id.entry(id).or_insert_with(|| {
        for x in more {
        if let Some(&known) = seen.get(&v) {
        if metas.puts.take().is_some() {
        if self.metas.all[k].values[way] == Val::NONE {
        if self.metas.solved == 0 {
        if v.tag() == Tag::Var {
        if w != first && kept.is_empty() {
        let (mut puts, mut reach) = self.metas.puts.take().unwrap_or_else(|| {
        let (t, more) = self.taken(t, false);
        let (t, way) = (self.metas.all[k].solution?, usize::from(full));
        let all = &mut self.metas.all;
        let first = self.force(v);
        let head = (v.stuck() && !self.metas.all.is_empty()).then(|| self.m.stuck_head(v))?;
        let head = if v.neutral() { self.spine(v).head } else { v };
        let id = self
        let k = *self.metas.by_id.get(&id)?;
        let k = self.number(id, Val::NONE);
        let k = self.number(id, Val::NONE);
        let levels = match self.m.view(head) {
        let metas = &mut self.metas;
        let mut cx = match self.metas.solved {
        let mut v = self.m.force(v);
        let mut w = first;
        let on = match self.m.kind(s.head) {
        let on = self.head_form(on);
        let on = self.through_these(self.m.part(v, 0), kept).v;
        let open = |(p, _)| self.metas.open_levels.is_some_and(|first| p >= first);
        let p = self.m.parts(s.head);
        let s = self.spine(v);
        let solution = full.then(|| self.solution(id, true)).flatten();
        let solution = self.solution(id, false)?;
        let ty = self.thunk(CLOSED, ty);
        let v = self.m.put(v, &mut puts, &mut reach);
        let w = self.head_form(v);
        let waits = match self.m.view(w) {
        levels
        loop {
        match self.m.view(head) {
        metas.solved += 1;
        metas.through.clear();
        seen.insert(v, waits);
        seen: &mut Map<Val, Option<Option<MetaId>>>,
        seen: &mut Map<Val, Option<Option<MetaId>>>,
        self.blocker(on, seen)
        self.m.meter.probe();
        self.m.meter.probe();
        self.metas.all[k].variable
        self.metas.open_levels = Some(first);
        self.metas.puts = Some((puts, reach));
        self.number(id, ty);
        self.solved > 0
        self.step();
        self.through_these(v, &[])
        solution.unwrap_or_else(|| self.meta(id))
        Some(self.m.replay(v, on))
        Some(self.metas.all.get(level.checked_sub(METAS)? as usize)?.id)
        Some(self.metas.all[k].values[way])
        use new::Kind::*;
        v
        v
        v: Val,
        v: Val,
        w
        waits
        while v.stuck() && self.metas.solved > 0 {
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
        };
        };
        };
        };
    ) -> Option<MetaId> {
    ) -> Option<Option<MetaId>> {
    /// Its solution, a closed term.
    /// Its type, a closed term. It is to be told before the first mention, which else finds none.
    /// its value, with other solutions folded and with all put in; `NONE` until it is asked for
    /// Of a universe or a constant.
    /// The last frame of a stuck value on what the rest comes to, if a solved metavariable heads it that is not `kept`.
    /// The levels from this one on are metavariables.
    /// The metavariable, solved or not, on which the frames of a stuck value stand.
    /// The open metavariable on which a head form is stuck. `seen`: of the arguments of native operations, what keeps each from being a literal, if anything can make it one.
    /// The term, and the context in which the kernel's rules can be asked of it: all solutions are put in, and its metavariables are further entries.
    /// Through definitions and solutions.
    /// until the next solution: what a call came to, and all solutions as one substitution
    /// Up to a folded definition, or a solved metavariable that is `kept`.
    /// What stands for it: `full`: its solution with all others put in, if it has one.
    /// With all solutions put in, for conversion and the kernel's rules.
    all: Vec<Meta>,
    by_id: Map<MetaId, usize>,
    fn but_for(
    fn by_its_solution(&mut self, v: Val, kept: &[MetaId]) -> Option<Val> {
    fn number(&mut self, id: MetaId, ty: Val) -> usize {
    fn solution(&mut self, id: MetaId, full: bool) -> Option<Val> {
    id: MetaId,
    open_levels: Option<u32>,
    pub(crate) fn blocker(
    pub(crate) fn declare(&mut self, id: MetaId, ty: TmId) {
    pub(crate) fn has_an_open_level(&mut self, v: Val) -> bool {
    pub(crate) fn head_form(&mut self, v: Val) -> Val {
    pub(crate) fn levels_are_open_from(&mut self, first: u32) {
    pub(crate) fn meta(&mut self, id: MetaId) -> Val {
    pub(crate) fn meta_at(&self, level: u32) -> Option<MetaId> {
    pub(crate) fn meta_at_the_head(&mut self, v: Val) -> Option<MetaId> {
    pub(crate) fn solve(&mut self, id: MetaId, solution: TmId) {
    pub(crate) fn solved(&mut self, v: Val) -> Val {
    pub(crate) fn taken_in(&mut self, cx: new::Cx, t: TmId) -> (new::Cx, new::Tm) {
    pub(crate) fn through_solutions(&mut self, v: Val) -> Whnf {
    pub(crate) fn through_these(&mut self, v: Val, kept: &[MetaId]) -> Whnf {
    pub(super) fn any_is_solved(&self) -> bool {
    pub(super) fn meta_as(&mut self, id: MetaId, full: bool) -> Val {
    puts: Option<(Puts, Reach)>,
    solution: Option<TmId>,
    solved: usize,
    through: Map<Val, Whnf>,
    values: [Val; 2],
    variable: Val,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A metavariable is a variable from the level [`METAS`] on. One that is solved stays folded in values, as a definition does, until it is read through.
const CLOSED: Scope = Scope::empty(Lenv::NONE);
impl Metas {
impl Reader<'_, '_> {
pub(super) struct Metas {
struct Meta {
use antt_terms::syntax::{MetaId, TmId};
use antt_values::{self as new, Lenv, Puts, Reach, Scope, Tag, Val, View};
use crate::hash::Map;
use super::read::{METAS, Reader, Whnf};
}
}
}
}
