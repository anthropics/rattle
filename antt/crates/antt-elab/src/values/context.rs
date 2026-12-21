// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The context of a goal or a refusal, made again, and the forms that are computed in it.

use super::calls::WrittenCalls;
use super::lets::{Lets, LetsShown};
use super::read::{How, METAS, Q, Reader, Unfolding};
use crate::elab::seen::Seen;
use crate::elab::{LevelKind, NfSpec};
use crate::hash::Set;
use antt_terms::syntax::{Ix, RecordId, Tm, TmId};
use antt_text::readback::{Stands, WrittenCall};
use antt_values::{Lenv, Scope, Val, View};
use std::cell::Cell;

/// The values of the variables, and the types of those that are bound or opened, as far as the job has them.
pub(crate) struct Context {
    pub(crate) env: Scope,
    pub(crate) types: Vec<Val>,
}

/// A term that was read back, and the calls that stand for parts of it.
pub(crate) type ReadWithCalls = (TmId, Vec<WrittenCall>);

const NOT_REESTABLISHED: &str = "antt could not re-establish the faces this stands under, so it was not normalized (an internal limitation, not a problem with the file)";

impl<'h> Reader<'_, 'h> {
    /// Level by level, each face put in at its depth.
    pub(crate) fn rebuilt(&mut self, spec: &NfSpec) -> Result<Context, &'static str> {
        let unopened = self.rebuilt_over(spec, None)?;
        match spec.opened.is_empty() {
            true => Ok(unopened),
            false => self.rebuilt_over(spec, Some(&unopened)),
        }
    }

    /// With `unopened`, the same context in which the names of `NfSpec::opened` are variables, those names are defined, and every other term variable stays as it is there.
    fn rebuilt_over(
        &mut self,
        spec: &NfSpec,
        unopened: Option<&Context>,
    ) -> Result<Context, &'static str> {
        let (mut env, mut types) = (Scope::empty(Lenv::NONE), Vec::new());
        let mut faces = spec.assumed.iter().peekable();
        let some_type = self.m.var(METAS as usize - 1, Val::NONE);
        for level in 0..=spec.depth {
            while let Some(&(face, _)) = faces.next_if(|it| it.1 == level) {
                let face = self.eval(env, face);
                let mut clauses = self.m.is_cof(face).then(|| self.m.clauses(face));
                let one = clauses
                    .as_mut()
                    .filter(|it| it.len() == 1)
                    .and_then(Iterator::next);
                let s = one.ok_or(NOT_REESTABLISHED)?;
                env = self.m.subst_scope(env, s);
                types.iter_mut().for_each(|ty| *ty = self.m.subst(*ty, s));
            }
            if level == spec.depth {
                break;
            }
            let at = |all: &[(TmId, u32)]| all.iter().find(|it| it.1 == level).map(|it| it.0);
            let (v, ty) = match (at(&spec.lets), spec.kinds[level as usize], unopened) {
                (Some(definition), ..) => (self.put_off(env, definition), Val::NONE),
                (_, LevelKind::Term, Some(unopened)) => {
                    let v = match at(&spec.opened) {
                        Some(t) => self.eval(unopened.env, t),
                        None => self.m.at_level(unopened.env, level),
                    };
                    (v, unopened.types[level as usize])
                }
                (_, LevelKind::Term, None) => {
                    let ty = at(&spec.types).map_or(some_type, |ty| self.eval(env, ty));
                    (self.m.var(level as usize, ty), ty)
                }
                (_, LevelKind::Dim, _) => (Val::dim(level), Val::NONE),
                (_, LevelKind::Cof, _) => (Val::cof_var(level), Val::NONE),
                (_, LevelKind::Prf, _) => (Val::STAR, Val::NONE),
            };
            env = self.m.push_on(env, v);
            types.push(ty);
        }
        match faces.peek() {
            Some(_) => Err(NOT_REESTABLISHED),
            None => Ok(Context { env, types }),
        }
    }

    /// A cell of its own for the value of a `let`, but for a variable or its field.
    pub(crate) fn put_off(&mut self, env: Scope, t: TmId) -> Val {
        let of = match self.ts.get(t) {
            Tm::Proj(of, _) => of,
            _ => t,
        };
        if let Tm::Var(Ix(x)) = self.ts.get(of)
            && let View::Var(_) = self.m.view(self.m.at_index(env, x))
        {
            return self.eval(env, t);
        }
        self.thunk(env, t)
    }

    /// What `read` makes of a value. If that shows a variable which no text can write and which a value of `NfSpec::opened` holds, it is read again with `NfSpec::wholes` written for
    /// their values, and taken so if no such variable is left. (An equal value at another type is not taken for it.) The second reading is made only if as many steps as the first took are left.
    fn by_name_if_that_reads_back(
        &mut self,
        cx: &Context,
        (spec, until): (&NfSpec, u64),
        read: &dyn Fn(&mut Self, Option<&Lets>) -> ReadWithCalls,
    ) -> ReadWithCalls {
        use crate::elab::derived::free_levels;
        let (ts, began) = (self.ts, self.steps());
        let plain = read(self, None);
        let unwritable = |l: u32| spec.names.unwritable.get(l as usize) == Some(&true);
        let mut held: Set<u32> = Set::default();
        for &(value, _) in &spec.opened {
            free_levels(ts, value, spec.depth, &mut |l| {
                held.extend(unwritable(l).then_some(l))
            });
        }
        let shows_one = |(t, calls): &ReadWithCalls| {
            let mut any = false;
            for (t, over) in (calls.iter().map(|c| (c.call, c.depth))).chain([(*t, spec.depth)]) {
                free_levels(ts, t, over, &mut |l| any |= held.contains(&l));
            }
            any
        };
        if held.is_empty() || 2 * self.steps() - began > until || !shows_one(&plain) {
            return plain;
        }
        let mut names = Lets::default();
        for &written in &spec.wholes {
            if let Some((index, fields)) = crate::elab::path_from_a_variable(ts, written)
                && let level = spec.depth - 1 - index.0
                && !unwritable(level)
            {
                // (a variable that no text can write may stand in the form as a part of a name)
                let mut told = spec.types.iter().find(|it| it.1 == level);
                told.inspect(|it| {
                    free_levels(ts, it.0, level, &mut |l| {
                        told = told.filter(|_| !unwritable(l))
