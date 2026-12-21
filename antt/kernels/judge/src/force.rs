// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.

use crate::data::ConInfo;
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId};
use crate::limit::Limit;
use crate::machine::Machine;
use crate::shape::APPLIES;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// An eliminator's parameters, motives and methods: a text in its environment, or values.
#[derive(Clone, Copy)]
enum Shared<'h> {
    Text(Env, &'h [Tm]),
    Values(Run<'h>),
}

/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
const UNROLLED: u32 = 1 << 17;
/// And how much work that may take at first.
const TRIAL: u64 = 1 << 13;

impl<'h> Machine<'h> {
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    #[inline(always)]
    pub fn force(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let known = self.cell(v);
        if known != Val::NONE && !known.waits() {
            return known;
        }
        let form = self.execute(v);
        assert!(!form.waits());
        form
    }

    /// The head form of a term's value.
    pub(crate) fn head(&mut self, env: Env, t: Tm) -> Val {
        self.meter.probe();
        let mark = self.sp;
        let v = self.run(env, t, Mode::Eager);
        self.sp = mark;
        self.force(v)
    }

    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    #[inline(always)]
    pub(crate) fn compute(&mut self, v: Val, mode: Mode) -> Next {
        match self.kind(v) {
            Kind::Call => self.unfold(v, mode),
            Kind::Op => self.operate(v, mode),
            Kind::Thunk => {
                let (env, t) = self.enter(v);
                go(env, t)
            }
            Kind::Moved | Kind::Coe | Kind::HCom | Kind::TCoe => done(self.force_cube(v)),
            Kind::Put => {
                self.meter.probe();
                self.tick();
                let (on, parts) = (self.part(v, 0), self.parts(v));
                let on = if mode == Mode::Folded {
                    self.open(on)
                } else {
                    self.force(on)
                };
                match self.aux(v).checked_sub(1) {
                    Some(label) => done(self.proj(on, Name(label))),
                    None => self.apply_now(on, Args::Values(parts.from(1)), mode),
                }
            }
            _ => {
                self.meter.probe();
                self.tick();
                let on = self.part(v, 0);
                let on = match mode {
                    Mode::Folded if on.waits() => self.step(on),
                    _ => self.force(on),
                };
                self.replay_next(v, on, mode)
            }
        }
    }

    /// The value that a thunk stands for, folded; any other value as it is.
    #[inline(always)]
    pub fn open(&mut self, v: Val) -> Val {
        if v.tag() == Tag::Cell {
            self.open_cell(v)
        } else {
            v
        }
    }

    fn open_cell(&mut self, mut v: Val) -> Val {
        self.meter.probe();
        let (mark, first) = (self.sp, self.pending.len());
        while v.tag() == Tag::Cell && matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put)
        {
            let known = self.cell(v);
            if known != Val::NONE && known.tag() != Tag::Cell {
                v = known;
                break;
            }
            self.pending.push(v);
            v = if known == Val::NONE {
                let next = self.compute(v, Mode::Folded);
                self.finish(next, Mode::Folded)
            } else {
                self.meter.tick(u64::from(self.pending.len() > first + 16));
                known
            };
            self.sp = mark;
        }
        (first..self.pending.len()).for_each(|k| self.set_cell(self.pending[k], v));
        self.pending.truncate(first);
        v
    }

    /// What an evaluation gives, if it takes no more than so much work. What was finished on the way stays in its cells.
    pub(crate) fn trial<T>(&mut self, work: u64, what: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let before = (self.sp, self.unrolling, self.r, self.conv.grounding);
        let (cells, trial) = (self.pending.len(), self.meter.set_aside(work));
        let forms = catch_unwind(AssertUnwindSafe(|| what(self)));
        let cut = self.meter.take_back(trial);
        let ends_it = |limit: &Limit| cut && *limit == Limit::Steps;
        match forms {
            Err(payload) if !payload.downcast_ref().is_some_and(ends_it) => resume_unwind(payload),
            Err(_) => {
                (self.sp, self.unrolling, self.r, self.conv.grounding) = before;
                self.pending.truncate(cells);
                None
            }
            Ok(value) => Some(value),
        }
    }

    /// A cell that stands for a value which no one has asked for yet.
    pub(crate) fn is_put_off(&self, cell: Val) -> bool {
        matches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Val::NONE
    }

    /// What a thunk's text gives, which may be put off in its turn; any other value opened.
    pub(crate) fn uncover(&mut self, v: Val) -> Val {
        if v.tag() != Tag::Cell || self.kind(v) != Kind::Thunk {
            return self.open(v);
        }
        if self.cell(v) == Val::NONE {
            let mark = self.sp;
            let (env, t) = self.enter(v);
            let value = self.eval(env, t);
            self.sp = mark;
            self.set_cell(v, value);
        }
        self.cell(v)
    }

    /// One step toward the head form of a value that waits.
    pub fn step(&mut self, v: Val) -> Val {
        self.meter.probe();
        match self.kind(v) {
            Kind::Thunk | Kind::Moved | Kind::Put => return self.open(v),
            Kind::Coe | Kind::HCom | Kind::TCoe => {
                if self.cell(v) == Val::NONE {
                    let mark = self.sp;
                    let next = self.force_cube(v);
                    self.sp = mark;
                    self.set_cell(v, next);
                }
                return self.cell(v);
            }
            _ => {}
        }
        if self.stepped(v).get() != Val::NONE.0 {
            return Val(self.stepped(v).get());
        }
        let mark = self.sp;
        let next = self.compute(v, Mode::Folded);
        let next = self.finish(next, Mode::Folded);
        self.sp = mark;
        kept(v.flags(), next);
        #[cfg(antt_lower_at_once)]
        self.audit(v, crate::held::Held::NONE, next);
        self.stepped(v).set(next.0);
        next
    }

    /// The elimination `frame`, made on `on` in place of its part 0.
    pub fn replay(&mut self, frame: Val, on: Val) -> Val {
        let mark = self.sp;
        let next = self.replay_next(frame, on, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = mark;
        v
    }

    #[inline(always)]
    fn replay_next(&mut self, frame: Val, on: Val, mode: Mode) -> Next {
        let (header, parts) = (self.header(frame), self.parts(frame));
        match header.kind() {
            Kind::App => self.apply(on, Args::Values(parts.from(1)), mode),
            Kind::Proj => done(self.proj(on, Name(header.aux()))),
            Kind::Elim => self.elim_on(
                header.aux(),
                parts.get(1),
                parts.from(2),
                on,
                Args::NONE,
                mode,
            ),
            _ => done(self.replay_cube(frame, on)),
        }
    }

    pub fn con(&mut self, c: ConId, fields: Run<'h>) -> Val {
        if let Some(numeral) = self.fold(c, fields) {
            return numeral;
        }
        match fields.is_empty() {
            true => Val::con0(c.0),
            false => self.mk(Kind::Con, c.0, fields.iter()),
        }
    }

    /// The constructor and the fields of a head form, a literal too.
    #[inline(always)]
    pub fn as_con(&mut self, v: Val) -> Option<(ConId, Run<'h>)> {
        match v.tag() {
            Tag::Con0 => Some((ConId(v.payload() as u32), Run::EMPTY)),
            Tag::Con => Some((ConId(self.aux(v)), self.parts(v))),
            Tag::Nat | Tag::Lit | Tag::Imm => Some(self.peel(v)),
            _ => None,
        }
    }

    /// The declaration and levels of a `Cases` or an `ElimPart`, and its arguments as an `ElimPart` of this sort.
    pub fn elim_part(&mut self, cases: Val, sort: Option<u32>) -> Val {
        let mark = self.sp;
        let part = if self.kind(cases) == Kind::Cases {
            let (env, t) = self.enter(cases);
            let Node::App(e, shared) = self.terms.node(t) else {
                unreachable!()
            };
            let e = self.eval(env, e);
            let next = self.apply(e, Args::Terms(env, shared), Mode::Folded);
            self.finish(next, Mode::Folded)
        } else {
            cases
        };
        self.sp = mark;
        let (parts, Some(sort)) = (self.parts(part), sort) else {
            return part;
        };
        let front = [parts.get(0), Val::nat(sort.into())];
        let all = front.into_iter().chain(parts.from(2).iter());
        self.make(
            Kind::ElimPart,
            Tag::Lam,
            self.aux(part),
            part.flags() & SYM,
            all,
        )
    }

    /// The eliminator of this sort at all its arguments.
    pub fn elim(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
        let mark = self.sp;
        let next = self.elim_on(sort, cases, indices, on, Args::NONE, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        self.sp = mark;
        v
    }

    pub(crate) fn elim_on(
        &mut self,
        sort: u32,
        cases: Val,
        indices: Run<'h>,
        on: Val,
        rest: Args<'h>,
        mode: Mode,
    ) -> Next {
        let on = self.open(on);
        let Some((c, fields)) = self.as_con(on) else {
            let v = match on.neutral() {
                true => self.mk_frame(
                    Kind::Elim,
                    sort,
                    on,
                    [cases].into_iter().chain(indices.iter()),
                ),
                false => self.elim_cube(sort, cases, indices, on),
            };
            return self.apply(v, rest, mode);
        };
        if self.kind(cases) == Kind::Cases {
            let (env, t) = self.enter(cases);
            let (_, shared) = self.terms.app(t).expect("cases");
            return self.iota(Shared::Text(env, shared), t, cases, c, fields, rest, mode);
        }
        self.iota(
            Shared::Values(self.parts(cases).from(2)),
            Tm(0),
            cases,
            c,
            fields,
            rest,
