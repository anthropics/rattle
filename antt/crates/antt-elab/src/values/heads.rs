// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is asked of closed terms, and of the heads of values.

use super::read::{A_STEP, Frame, Q, Reader, Unfolding};
use crate::elab::error::{Call, Then};
use crate::elab::{HEAD_STEPS, NATIVE_ARGUMENTS, Natives, seen::Seen};
use antt_terms::globals::DefBody;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_values::{Cx, Lenv, Levels, Machine, Scope, Stopped, Val, View};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// How [`Reader::call_at_the_head`] copies an argument, given what has been read, and a head.
pub(crate) type ShowsForAHost<'s> = (
    &'s dyn Fn(&antt_terms::trace::Trace, TmId) -> crate::message::Part,
    &'s dyn Fn(TmId) -> antt_text::show::Node,
);

/// What unwinds, but for a limit of the machine's, which the machine is to catch.
fn but_for_limits<T>(work: impl FnOnce() -> T) -> std::thread::Result<T> {
    match catch_unwind(AssertUnwindSafe(work)) {
        Err(limit) if limit.is::<antt_values::Limit>() => resume_unwind(limit),
        it => it,
    }
}

impl Reader<'_, '_> {
    /// Nothing in scope, and these symbols held.
    pub(crate) fn holding(&mut self, symbols: &[DefId]) -> Scope {
        let all = symbols.iter().map(|p| self.m.symbol_id(p.0)).collect();
        Scope::empty(Lenv::new(Levels::NONE, self.m.held_of(all)))
    }

    /// Whether the closed term, which holds no metavariable, has this type, or with none some type, by the kernel's rules.
    pub(crate) fn checks(&mut self, at: Scope, t: TmId, ty: Option<Val>) -> bool {
        let (cx, t) = (Cx::empty(at.lv), super::taken(self.g, self.m, &[t])[0]);
        self.m.names_lines = false;
        let checks = match ty {
            Some(ty) => self.m.check_in(cx, t, ty).is_ok(),
            None => self.m.infer_in(cx, t).is_ok(),
        };
        self.m.names_lines = true;
        checks
    }

    /// What `work` gives, or which of the task's `limits` it met.
    pub(crate) fn catch<T>(
        &mut self,
        limits: Limits,
        work: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Resource> {
        let caught = antt_values::view::catch(self, |r| r.m, |r| but_for_limits(|| work(r)));
        let found = match caught {
            Ok(Ok(it)) => Ok(it),
            Ok(Err(it)) => match it.downcast::<ResourceLimitExceeded>() {
                Ok(met) => Err(met.resource),
                Err(bug) => resume_unwind(bug),
            },
            Err(Stopped::Limit(it)) => Err(super::met(it, limits, (0, 0)).resource),
            Err(Stopped::Broke) => unreachable!("caught inside"),
        };
        found.inspect_err(|met| self.so_far.1.borrow_mut().push(*met))
    }

    /// What `work` gives, if it takes no more than so many steps. The task may go on.
    pub(crate) fn within<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let done = antt_values::view::within(
            self,
            |r| r.m,
            A_STEP * steps,
            |r| but_for_limits(|| work(r)),
        );
        done.map(|it| it.unwrap_or_else(|other| resume_unwind(other)))
    }

    /// `v` with its calls folded, if that takes no more than so many steps.
    pub(crate) fn shown_within(&mut self, depth: u32, v: Val, steps: u64) -> Option<TmId> {
        let q = Q::new(depth).until(self.steps().saturating_add(steps));
        let t = self.quote_in(q, v, Unfolding::Nothing);
        (self.steps() <= q.until).then_some(t)
    }

    /// The constant that the head of a stuck value is, and whether it is sealed or taken out of its subtype.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "the value holds it"
    )]
    pub(crate) fn rigid(&mut self, head: Val) -> Option<(DefId, bool)> {
        if let View::OutS(of) = self.m.view(head) {
            let of = self.m.force(of);
            return matches!(self.m.view(of), View::Rigid(.., args) if args.is_empty())
                .then(|| self.reference(of).map(|it| (it.0, true)))?;
        }
        let d = self.reference(head)?.0;
        Some((d, self.g.def(d)?.body == DefBody::Sealed))
    }

    /// The abstract definition that `v` is stuck on. A call of a native operation is stuck on what the first part of its arguments that is no literal is stuck on,
    /// or else on the operation.
    pub(crate) fn stuck_on(&mut self, natives: Natives<'_>, v: Val) -> Option<DefId> {
        // (what is still to be looked at, the next one last; all but the first are to be literals)
        let (mut todo, mut operation) = (vec![v], None);
        for _ in 0..NATIVE_ARGUMENTS {
            let Some(v) = todo.pop() else { break };
            let v = self.m.force(v);
            match self.m.view(v) {
                _ if Machine::is_literal(v) => {}
                View::Con(c, fields) if operation.is_some() => {
                    let c = self.con(c);
                    let proof = |k| natives.proof_fields.contains(&(c.data, c.con, k));
                    let fields = fields.iter().zip(0..fields.len() as u32).rev();
                    todo.extend(fields.filter(|it| !proof(it.1)).map(|it| it.0));
