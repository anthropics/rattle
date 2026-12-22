











                            return true;
                        .and_then(|ty| self.m.field_by_name(ty, value, field));
                        .is_none_or(|below| self.paths_from(seen, below, until, way, to));
                        .map(|ty| self.m.force(ty))
                        break None;
                        break Some(id);
                        if labels.all(|(k, &it)| self.m.text_of(it) == k.to_string()) {
                        let id = RecordId(self.m.outer_id(id.0).1);
                        let mut labels = self.m.terms.labels(labels).iter().enumerate();
                        None => self.m.at_level(unopened.env, level),
                        seen.record_read(id);
                        Some(t) => self.eval(unopened.env, t),
                        told = told.filter(|_| !unwritable(l))
                        }
                    && (below.filter(|_| way.len() < DEEPEST))
                    (self.m.var(level as usize, ty), ty)
                    (v, unopened.types[level as usize])
                    .and_then(Iterator::next);
                    .as_mut()
                    .filter(|it| it.len() == 1)
                    _ => return true,
                    continue;
                    fields.push((label, (!is_parent).then_some(field)));
                    free_levels(ts, it.0, level, &mut |l| {
                    let field = self.m.name(&ts.name_str(*field));
                    let ty = at(&spec.types).map_or(some_type, |ty| self.eval(env, ty));
                    let v = match at(&spec.opened) {
                    passed.push(label);
                    self.m.at_level(cx.env, level),
                    to_come.push(field);
                    told.map(|_| cx.types[level as usize]),
                    ty = ty
                    value = self.m.proj(value, field);
                    View::Record(id, ..) => {
                    View::RecTy(labels, _) => {
                    View::Sub(of, ..) => ty = of,
                    }
                    }
                    })
                    };
                && !unwritable(level)
                && let level = spec.depth - 1 - index.0
                (_, LevelKind::Cof, _) => (Val::cof_var(level), Val::NONE),
                (_, LevelKind::Dim, _) => (Val::dim(level), Val::NONE),
                (_, LevelKind::Prf, _) => (Val::STAR, Val::NONE),
                (_, LevelKind::Term, None) => {
                (_, LevelKind::Term, Some(unopened)) => {
                (Some(definition), ..) => (self.put_off(env, definition), Val::NONE),
                );
                ..Unfolding::Everything.into()
                ..WrittenCalls::at(seen, spec, &read)
                ..WrittenCalls::at(seen, spec, &read)
                // (a variable that no text can write may stand in the form as a part of a name)
                break;
                calls: Some(stands),
                computes_arguments: room.is_some(),
                eliminators_as_written: true,
                ended
                env = self.m.subst_scope(env, s);
                fields.reverse();
                for field in &fields {
                free_levels(ts, t, over, &mut |l| any |= held.contains(&l));
                held.extend(unwritable(l).then_some(l))
                if !passed.contains(&label) {
                if declared.is_some_and(|id| seen.field_is_hidden(id, k)) {
                if is_parent {
                let (mut value, mut ty) = (
                let ended = self.steps() <= until
                let face = self.eval(env, face);
                let field = (self.m.proj(v, label), self.m.field_type(ty, v, k));
                let is_parent = declared.is_some_and(|id| seen.looks_through(id, k, None));
                let mut clauses = self.m.is_cof(face).then(|| self.m.clauses(face));
                let mut told = spec.types.iter().find(|it| it.1 == level);
                let one = clauses
                let s = one.ok_or(NOT_REESTABLISHED)?;
                lets: (lets.as_ref()).map(|it| LetsShown::new(it, stands != Stands::AsAGoal)),
                match self.m.view(ty) {
                names,
                names,
                names.list_at(self.force(value).v, ty, (level, fields));
                None => return ended,
                room,
                room,
                shortens,
                Some(_) => return false,
                Some(next) if ended && self.steps() <= until => (v, ty) = next,
                statements,
                to.push(way.clone());
                told.inspect(|it| {
                ty = self.m.force(ty);
                types.iter_mut().for_each(|ty| *ty = self.m.subst(*ty, s));
                way.pop();
                way.push(self.m.text_of(label));
                written_calls: Some(&calls),
                }
                }
                }
                }
                }
                }
                }
                });
            && let View::Var(_) = self.m.view(self.m.at_index(env, x))
            (shown, calls.kept.into_inner())
            (t, calls.kept.into_inner())
            _ => t,
            all.inspect(|(room, all)| room.set(*all));
            any
            env = self.m.push_on(env, v);
            false => self.rebuilt_over(spec, Some(&unopened)),
            for (k, &label) in self.m.terms.labels(self.m.labels(ty)).iter().enumerate() {
            for (t, over) in (calls.iter().map(|c| (c.call, c.depth))).chain([(*t, spec.depth)]) {
            free_levels(ts, value, spec.depth, &mut |l| {
            if let Some((index, fields)) = crate::elab::path_from_a_variable(ts, written)
            if level == spec.depth {
            if way.is_empty() {
            let (v, ty) = match (at(&spec.lets), spec.kinds[level as usize], unopened) {
            let at = |all: &[(TmId, u32)]| all.iter().find(|it| it.1 == level).map(|it| it.0);
            let calls = WrittenCalls {
            let calls = WrittenCalls {
            let declared = loop {
            let ended = fields.into_iter().all(|(label, below)| {
            let how = How {
            let mut any = false;
            let mut fields = Vec::new();
            let shown = r.quote_computed(Q::new(spec.depth), v, &calls, proofs);
            let t = r.quote_how(Q::new(spec.depth).until(until), v, how);
            match to_come.pop() {
            None => Ok(Context { env, types }),
            return plain;
            return self.eval(env, t);
            Some(_) => Err(NOT_REESTABLISHED),
            Tm::Proj(of, _) => of,
            true => Ok(unopened),
            types.push(ty);
            while let Some(&(face, _)) = faces.next_if(|it| it.1 == level) {
            {
            }
            }
            }
            }
            }
            }
            }
            });
            });
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (cx, seen, spec): (&Context, Seen<'_>, &NfSpec),
        (cx, seen, spec): (&Context, Seen<'_>, &NfSpec),
        (mut v, mut ty): (Val, Val),
        (room, proofs): (Option<&Cell<u32>>, Option<&super::proofs::Proofs<'_>>),
        (spec, until): (&NfSpec, u64),
        (until, [statements, shortens]): (u64, [Option<&Cell<bool>>; 2]),
        (v, stands): (Val, Stands),
        // (and so on behind the parent, whose fields are written as its own; of parents with one name the nearest is meant)
        // (taken before the reading, so the match can miss a call here that the closure tells: it is the same call)
        const DEEPEST: usize = 3;
        cx: &Context,
        for &(value, _) in &spec.opened {
        for &written in &spec.wholes {
        for level in 0..=spec.depth {
        if held.is_empty() || 2 * self.steps() - began > until || !shows_one(&plain) {
        if let Tm::Var(Ix(x)) = self.ts.get(of)
        if shows_one(&named) { plain } else { named }
        let (mut env, mut types) = (Scope::empty(Lenv::NONE), Vec::new());
        let (mut passed, mut to_come) = (Vec::new(), Vec::new());
        let (ts, began) = (self.ts, self.steps());
        let all = room.map(|room| (room, room.get()));
        let lets = self.lets_at(cx.env, &spec.named);
        let mut faces = spec.assumed.iter().peekable();
        let mut held: Set<u32> = Set::default();
        let mut names = Lets::default();
        let named = read(self, Some(&names));
        let of = match self.ts.get(t) {
        let plain = read(self, None);
        let read = spec.place.read.and(&self.reads());
        let read = spec.place.read.and(&self.reads());
        let shows_one = |(t, calls): &ReadWithCalls| {
        let some_type = self.m.var(METAS as usize - 1, Val::NONE);
        let unopened = self.rebuilt_over(spec, None)?;
        let unwritable = |l: u32| spec.names.unwritable.get(l as usize) == Some(&true);
        loop {
        match faces.peek() {
        match spec.opened.is_empty() {
        read: &dyn Fn(&mut Self, Option<&Lets>) -> ReadWithCalls,
        room: Option<&Cell<u32>>,
        seen: Seen<'_>,
        self.by_name_if_that_reads_back(cx, (spec, until), &|r, names| {
        self.by_name_if_that_reads_back(cx, (spec, until), &|r, names| {
        self.thunk(env, t)
        spec: &NfSpec,
        to: &mut Vec<Vec<String>>,
        unopened: Option<&Context>,
        until: u64,
        until: u64,
        use crate::elab::derived::free_levels;
        v: (Option<Val>, Val),
        way: &mut Vec<String>,
        {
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
        };
        };
    ) -> bool {
    ) -> ReadWithCalls {
    ) -> ReadWithCalls {
    ) -> ReadWithCalls {
    ) -> Result<Context, &'static str> {
    /// `v` computed where something fires or a long call shrinks, as far as `until` steps go.
    /// A cell of its own for the value of a `let`, but for a variable or its field.
    /// Appends to `to` the label paths of the fields of `v : ty`, each behind `way`. False if more than `until` steps were spent.
    /// Level by level, each face put in at its depth.
    /// their values, and taken so if no such variable is left. (An equal value at another type is not taken for it.) The second reading is made only if as many steps as the first took are left.
    /// What `read` makes of a value. If that shows a variable which no text can write and which a value of `NfSpec::opened` holds, it is read again with `NfSpec::wholes` written for
    /// What is shown of the normal form of `v`. `room`: how many values a reading may read, and afterward how many were left. With it the arguments of the calls that are shown are computed too.
    /// With `unopened`, the same context in which the names of `NfSpec::opened` are variables, those names are defined, and every other term variable stays as it is there.
    fn by_name_if_that_reads_back(
    fn rebuilt_over(
    pub(crate) env: Scope,
    pub(crate) fn computed(
    pub(crate) fn normal_as_shown(
    pub(crate) fn paths_from(
    pub(crate) fn put_off(&mut self, env: Scope, t: TmId) -> Val {
    pub(crate) fn rebuilt(&mut self, spec: &NfSpec) -> Result<Context, &'static str> {
    pub(crate) types: Vec<Val>,
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The context of a goal or a refusal, made again, and the forms that are computed in it.
/// A term that was read back, and the calls that stand for parts of it.
/// The values of the variables, and the types of those that are bound or opened, as far as the job has them.
const NOT_REESTABLISHED: &str = "antt could not re-establish the faces this stands under, so it was not normalized (an internal limitation, not a problem with the file)";
impl<'h> Reader<'_, 'h> {
pub(crate) struct Context {
pub(crate) type ReadWithCalls = (TmId, Vec<WrittenCall>);
use antt_terms::syntax::{Ix, RecordId, Tm, TmId};
use antt_text::readback::{Stands, WrittenCall};
use antt_values::{Lenv, Scope, Val, View};
use crate::elab::seen::Seen;
use crate::elab::{LevelKind, NfSpec};
use crate::hash::Set;
use std::cell::Cell;
use super::calls::WrittenCalls;
use super::lets::{Lets, LetsShown};
use super::read::{How, METAS, Q, Reader, Unfolding};
}
}
