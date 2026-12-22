












                            .all(|it| matches!(it, Frame::App(_) | Frame::Proj(_)))
                            .filter_map(Frame::argument),
                            .iter()
                            .iter()
                            .rev()
                        && s.frames
                        (show.0)(&r.reads(), t)
                        .flatten()
                        .flatten();
                        .then(|| r.within(SHARE, read))
                        break;
                        r.m.meter.tick(A_STEP * a_copy);
                        return Some((r.quote_def_ref(named, lv), s.frames, lacks));
                        return Some(d);
                        s.frames[..s.arguments()]
                    );
                    _ => return None,
                    if !natives.ops.contains(&d) {
                    if let Some((named, lacks)) = seen.named_by_the_host(d)
                    let (d, lv) = r.reference(s.head)?;
                    let c = self.con(c);
                    let fields = fields.iter().zip(0..fields.len() as u32).rev();
                    let proof = |k| natives.proof_fields.contains(&(c.data, c.con, k));
                    let read = (r.steps() < until)
                    let read = |r: &mut Self| r.shown_within(depth, x, SHARE / 2);
                    let s = r.spine(w.v);
                    let s = self.spine(v);
                    let Some((d, true)) = self.rigid(s.head) else {
                    let term = read.map(|t| {
                    operation = operation.or(Some(d));
                    r.step();
                    then.len().min(place as usize),
                    Then::Argument { term, call },
                    Then::Argument { term, call: None }
                    todo.clear();
                    todo.extend(
                    todo.extend(fields.filter(|it| !proof(it.1)).map(|it| it.0));
                    View::Data(..) | View::Record(..) => r.constant(w.v),
                    View::Type(l) => (r.ts.add(Tm::Type(r.level(l))), antt_values::Run::EMPTY),
                    w = r.unfolding(w);
                    {
                    }
                    }
                    });
                    };
                );
                *its = Some(call(head, written(self, &frames), lacks));
                .then(|| self.reference(of).map(|it| (it.0, true)))?;
                _ => break,
                _ => unreachable!("arguments and fields alone"),
                _ if Machine::is_literal(v) => {}
                _ if v.stuck() => {
                Err(bug) => resume_unwind(bug),
                Frame::App(x) => {
                Frame::Proj(label) => Then::Field(r.m.text_of(label)),
                head: (show.1)(head),
                let (head, args) = match r.m.view(w.v) {
                let (term, call) = (None, None);
                let mut w = r.force(v);
                Ok(met) => Err(met.resource),
                Some((head, args.iter().map(Frame::App).collect(), Vec::new()))
                then,
                then.insert(
                View::Con(c, fields) if operation.is_some() => {
                while w.glued {
                }
                }
                }
                }
                };
            (r.steps() < until).then_some(())?;
            _ => None,
            A_STEP * steps,
            Call {
            Err(Stopped::Broke) => unreachable!("caught inside"),
            Err(Stopped::Limit(it)) => Err(super::met(it, limits, (0, 0)).resource),
            for place in lacks {
            Frame::App(x) => Some(*x),
            if let (Then::Argument { call: its, .. }, Some((head, frames, lacks))) = (step, below) {
            let of = self.m.force(of);
            let Some(v) = todo.pop() else { break };
            let v = self.m.force(v);
            match self.m.view(v) {
            None => self.m.infer_in(cx, t).is_ok(),
            Ok(Err(it)) => match it.downcast::<ResourceLimitExceeded>() {
            Ok(Ok(it)) => Ok(it),
            r.within(SHARE, |r| {
            return matches!(self.m.view(of), View::Rigid(.., args) if args.is_empty())
            self,
            Some(ty) => self.m.check_in(cx, t, ty).is_ok(),
            Vec::from_iter(frames.iter().map(|frame| match *frame {
            |r| but_for_limits(|| work(r)),
            |r| r.m,
            }
            }
            }
            }
            }))
            })?
            },
        &mut self,
        &mut self,
        (seen, show): (Seen<'_>, &ShowsForAHost<'_>),
        (self.steps() <= q.until).then_some(t)
        );
        // (a copy counts no step, and costs by the size of the context)
        // (all heads are sought before the copies spend the steps)
        // (what is still to be looked at, the next one last; all but the first are to be literals)
        checks
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        const SHARE: u64 = HEAD_STEPS / 16;
        depth: u32,
        done.map(|it| it.unwrap_or_else(|other| resume_unwind(other)))
        Err(limit) if limit.is::<antt_values::Limit>() => resume_unwind(limit),
        for (step, below) in then.iter_mut().zip(below) {
        for _ in 0..NATIVE_ARGUMENTS {
        found.inspect_err(|met| self.so_far.1.borrow_mut().push(*met))
        if let View::OutS(of) = self.m.view(head) {
        it => it,
        let (cx, t) = (Cx::empty(at.lv), super::taken(self.g, self.m, &[t])[0]);
        let (head, frames, lacks) = found(self, v)?;
        let (mut todo, mut operation) = (vec![v], None);
        let a_copy = u64::from(depth).clamp(SHARE / 4, 2 * SHARE);
        let all = symbols.iter().map(|p| self.m.symbol_id(p.0)).collect();
        let below = Vec::from_iter(frames.iter().map(|it| found(self, it.argument()?)));
        let call = |head, mut then: Vec<Then>, lacks: Vec<u32>| {
        let caught = antt_values::view::catch(self, |r| r.m, |r| but_for_limits(|| work(r)));
        let checks = match ty {
        let d = self.reference(head)?.0;
        let done = antt_values::view::within(
        let found = match caught {
        let found = |r: &mut Self, v| {
        let mut then = written(self, &frames);
        let q = Q::new(depth).until(self.steps().saturating_add(steps));
        let t = self.quote_in(q, v, Unfolding::Nothing);
        let written = |r: &mut Self, frames: &[Frame]| {
        limits: Limits,
        match self {
        operation
        reason = "the value holds it"
        Scope::empty(Lenv::new(Levels::NONE, self.m.held_of(all)))
        self.m.names_lines = false;
        self.m.names_lines = true;
        Some((d, self.g.def(d)?.body == DefBody::Sealed))
        Some(call(head, then, lacks))
        until: u64,
        v: Val,
        work: impl FnOnce(&mut Self) -> T,
        }
        }
        }
        }
        };
        };
        };
        };
        };
    #[expect(
    &'s dyn Fn(&antt_terms::trace::Trace, TmId) -> crate::message::Part,
    &'s dyn Fn(TmId) -> antt_text::show::Node,
    ) -> Option<Call> {
    ) -> Result<T, Resource> {
    )]
    /// `v` unfolded at its head, one definition at a time, until a definition that the host names stands there under arguments and fields alone, or a data type, a record type
    /// `v` with its calls folded, if that takes no more than so many steps.
    /// Neither begins past `until`.
    /// Nothing in scope, and these symbols held.
    /// or a universe; and its arguments likewise. The search for one head is given up after a sixteenth of [`HEAD_STEPS`], and the writing out of one argument after half of that.
    /// or else on the operation.
    /// The abstract definition that `v` is stuck on. A call of a native operation is stuck on what the first part of its arguments that is no literal is stuck on,
    /// The constant that the head of a stuck value is, and whether it is sealed or taken out of its subtype.
    /// What `work` gives, if it takes no more than so many steps. The task may go on.
    /// What `work` gives, or which of the task's `limits` it met.
    /// Whether the closed term, which holds no metavariable, has this type, or with none some type, by the kernel's rules.
    match catch_unwind(AssertUnwindSafe(work)) {
    pub(crate) fn argument(&self) -> Option<Val> {
    pub(crate) fn call_at_the_head(
    pub(crate) fn catch<T>(
    pub(crate) fn checks(&mut self, at: Scope, t: TmId, ty: Option<Val>) -> bool {
    pub(crate) fn holding(&mut self, symbols: &[DefId]) -> Scope {
    pub(crate) fn rigid(&mut self, head: Val) -> Option<(DefId, bool)> {
    pub(crate) fn shown_within(&mut self, depth: u32, v: Val, steps: u64) -> Option<TmId> {
    pub(crate) fn stuck_on(&mut self, natives: Natives<'_>, v: Val) -> Option<DefId> {
    pub(crate) fn within<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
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
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is asked of closed terms, and of the heads of values.
/// How [`Reader::call_at_the_head`] copies an argument, given what has been read, and a head.
/// What unwinds, but for a limit of the machine's, which the machine is to catch.
fn but_for_limits<T>(work: impl FnOnce() -> T) -> std::thread::Result<T> {
impl Frame {
impl Reader<'_, '_> {
pub(crate) type ShowsForAHost<'s> = (
use antt_terms::globals::DefBody;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_values::{Cx, Lenv, Levels, Machine, Scope, Stopped, Val, View};
use crate::elab::error::{Call, Then};
use crate::elab::{HEAD_STEPS, NATIVE_ARGUMENTS, Natives, seen::Seen};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use super::read::{A_STEP, Frame, Q, Reader, Unfolding};
}
}
}
