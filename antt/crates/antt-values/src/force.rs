// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.

use crate::data::{ConInfo, any_node};
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId, DefId};
use crate::hash::Set;
use crate::limit::Limit;
use crate::machine::{KEPT, Machine, head_of};
use crate::native::arity;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// An eliminator's parameters, motives and methods: a text in its environment, or values.
#[derive(Clone, Copy)]
enum Shared<'h> {
    Text(Env, &'h [Tm]),
    Values(Run<'h>),
}

/// A call under way in a direct run, for which no object has been made. Its key lies on the stack.
#[derive(Clone, Copy)]
pub(crate) struct Activation {
    kind: Kind,
    aux: u32,
    flags: u64,
    from: usize,
    to: usize,
    began: u64,
}

/// The work from which a call's head form is remembered, and from which it is kept until the task ends.
const WORTH: [u64; 2] = [32, 2048];
/// Every 32 calls remembered in vain double the first, up to the second.
const IN_VAIN: u64 = 6 * 32;
/// In `heads`, above their count: such a call has been remembered.
const REMEMBERED: u64 = 2 * KEPT;
/// How many calls, each in the last place of the one before, may be remembered.
const AT_ONCE: usize = 8;
/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
const UNROLLED: u32 = 1 << 17;
/// And how much work that may take at first.
const TRIAL: u64 = 1 << 13;

impl<'h> Machine<'h> {
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    #[inline(always)]
    pub fn force(&mut self, v: Val) -> Val {
        let v = self.force_once(v);
        if v.stale() { self.force_again(v) } else { v }
    }

    fn force_again(&mut self, mut v: Val) -> Val {
        let mut turns = 0;
        while v.stale() {
            let new = self.peek_on(v, &mut turns);
            if new.stale() {
                return new;
            }
            v = self.force_once(new);
        }
        v
    }

    /// Solutions that come to each other on a face form a ring, so a long way through them is counted.
    #[inline(always)]
    fn one_more_turn(&mut self, turns: &mut u32) {
        match *turns {
            65536 => self.meter.tick_steps(1),
            _ => *turns += 1,
        }
    }

    /// Through the blanks that have been solved; nothing is unfolded. A long run of steps that count nothing is gone once.
    #[inline(always)]
    pub fn peek(&mut self, v: Val) -> Val {
        self.peek_on(v, &mut 0)
    }

    #[inline(always)]
    fn peek_on(&mut self, mut v: Val, turns: &mut u32) -> Val {
        let (mut from, mut run) = (v, 0);
        while v.stale() {
            let left = self.meter.left();
            let new = self.resolved(v);
            let free = self.meter.left() == left;
            if run > 2 && !(free && new != v && new.stale()) {
                self.blanks.ended.put([from.0], v.0);
            }
            if new == v {
                break;
            }
            (v, from, run) = if free {
                (new, from, 3.min(run + 1))
            } else {
                (new, new, 0)
            };
            if run == 2 {
                v = (Val(self.blanks.ended.get([from.0])).some()).unwrap_or(v);
            }
            self.one_more_turn(turns);
        }
        v
    }

    #[inline(always)]
    fn force_once(&mut self, v: Val) -> Val {
        if !v.waits() {
            return v;
        }
        let known = self.cell(v);
        if known != Val::NONE && !known.waits() {
            return known;
        }
        self.force_slow(v)
    }

    fn force_slow(&mut self, v: Val) -> Val {
        let lazily = self.lazily && (v.flags() & OPEN != 0 || !self.keeps_folded);
        if lazily && !self.by_turns {
            return self.force_by_turns(v);
        }
        let mode = if lazily { Mode::Eager } else { Mode::Direct };
        let form = self.drive(mode, |_| done(v));
        assert!(!form.waits());
        form
    }

    /// A lazy run meets each argument anew, so a long one takes turns with a direct run, which computes arguments first
    /// and remembers calls.
    #[inline(never)]
    fn force_by_turns(&mut self, v: Val) -> Val {
        let (mut work, mut needed) = (TRIAL, 0);
        loop {
            for lazily in [true, false] {
                self.meter.unpaid = 0;
                let run = self.trial(work, |m| {
                    (m.lazily, m.by_turns) = (lazily, true);
                    m.force_slow(v)
                });
                if let Some(form) = run {
                    return form;
                }
                if lazily {
                    needed = self.meter.unpaid;
                }
            }
            // (what a lazy run asks for is needed, so no turn is taken that cannot pay the charge that ended this one)
            work = work.saturating_mul(4);
            if work < needed && needed < self.meter.left().saturating_sub(work) {
                work += needed;
            } else if work < needed && self.meter.has_only_the_limit() {
                self.need.felt = self.need.felt.or(Some(Limit::Steps));
            }
        }
    }

    /// The head form by a direct run, if that takes no more than `work`.
    pub fn force_directly(&mut self, v: Val, work: u64) -> Option<Val> {
        self.trial(work, |m| {
            m.lazily = false;
            m.force(v)
        })
    }

    /// The head form of a term's value.
    #[inline(always)]
    pub(crate) fn head(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        match self.terms.var(t) {
            Some(x) if self.get(env, x).as_unmade().is_none() => self.force(self.get(env, x)),
            _ => self.head_slow(env, t, mode),
        }
    }

    #[inline(never)]
    fn head_slow(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        self.meter.probe();
        if let Some(n) = self.terms.nat(t) {
            return Val::nat(n);
        }
        if mode != Mode::Direct {
            return self.drive_text(env, t, mode);
        }
        if let Some((f, args)) = self.terms.app(t)
            && let Some((d, ls)) = self.terms.def(f)
            && let row = self.def_row(d)
            && row.op != 0
            && args.len() == arity(row.op)
        {
            self.meter.probe();
            let (mark, lv) = (self.sp, self.lenv_of(env.lv, f, ls));
            let v = self.direct_op(d, &row, lv, Run::EMPTY, &Args::Terms(env, args));
            self.sp = mark;
            return self.force(v);
        }
        match self.terms.var(t) {
            Some(x) => self.head_unmade(env, x, mode),
            None => self.drive_text(env, t, mode),
        }
    }

    #[inline(never)]
    fn drive_text(&mut self, env: Env, t: Tm, mode: Mode) -> Val {
        self.drive(mode, |_| go(env, t))
    }

    #[inline(never)]
    fn head_unmade(&mut self, env: Env, x: u32, mode: Mode) -> Val {
        self.meter.probe();
        let v = match self.get(env, x).as_unmade() {
            Some((at, ARGUMENT)) => match self.put_off(at.payload()) {
                Ok(v) => self.force(v),
                Err((outer, t)) => {
                    let v = self.head(outer, t, mode);
                    self.settle_argument(at.payload(), v);
                    v
                }
            },
            _ => self.drive(mode, |m| m.recur(env, x, Args::NONE)),
        };
        self.slot(env.top - 1 - x as usize).set(v.0);
        v
    }

    /// What is not in the last place: a function that awaits further arguments.
    pub(crate) fn inner(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
        self.meter.probe();
        if mode == Mode::Direct {
            return self.drive_to(mode, true, start);
        }
        let next = start(self);
        self.finish(next, mode)
    }

    /// Goes on until there is a head form, and gives it to all that waited for it.
    #[inline(always)]
    fn drive(&mut self, mode: Mode, start: impl FnOnce(&mut Self) -> Next) -> Val {
        self.drive_to(mode, false, start)
    }

    /// `function`: or a call that is short of arguments.
    #[inline(always)]
    fn drive_to(
        &mut self,
        mode: Mode,
        function: bool,
        start: impl FnOnce(&mut Self) -> Next,
    ) -> Val {
        self.meter.probe();
        // (what is broken off at depth is dear to leave)
        self.meter.toll(6);
        self.meter.enters();
        let (mark, cells, began) = (self.sp, self.pending.len(), self.meter.spent());
        let outer = (self.base, self.floor, self.outer_calls, self.older);
        (self.base, self.floor, self.outer_calls) = (mark, mark, self.calls.len());
        if self.older == 0 {
            self.older = self.heap_top();
        }
        let next = start(self);
        let v = self.drive_on(next, mode, function);
        let v = if v.stale() && !function {
            self.force_again(v)
        } else {
            v
        };
        if self.pending.len() > cells || self.calls.len() > self.outer_calls {
            self.hand_out(v, cells, began);
        }
        (
            self.sp,
            (self.base, self.floor, self.outer_calls, self.older),
        ) = (mark, outer);
        self.meter.leaves();
        v
    }

    fn drive_on(&mut self, mut next: Next, mode: Mode, function: bool) -> Val {
        self.meter.probe();
        let mut thunk = Val::NONE;
        loop {
            let mut v = self.finish(next, mode);
            // a thunk keeps the folded form, unless that is another thunk
            if thunk != Val::NONE {
                match v.tag() {
                    Tag::Cell => self.pending.push(thunk),
                    _ => self.set_cell(thunk, v),
                }
            }
            while v.waits() && self.cell(v) != Val::NONE {
                v = self.cell(v);
            }
            if !v.waits() || function && self.awaits_more(v) {
                return v;
            }
            self.sp = self.floor;
            thunk = Val::NONE;
            match self.kind(v) {
                // (whoever reads it later finds its calls folded)
                Kind::Thunk | Kind::Moved | Kind::Put
                    if v.flags() & OPEN != 0 || v.payload() < self.older || self.keeps_folded =>
                {
                    next = done(self.open_cell(v));
                    continue;
                }
                Kind::Coe | Kind::HCom | Kind::TCoe if self.lazily => {
                    next = done(self.step(v));
                    continue;
                }
                Kind::Thunk | Kind::Moved | Kind::Put => thunk = v,
                _ => self.pending.push(v),
            }
            next = self.compute(v, mode);
        }
    }

    /// Of what was under way from these places of `pending` and `calls` on: the innermost call, or cases.
    pub(crate) fn under_way(&self, [cells, calls]: [usize; 2]) -> Option<(Kind, u32)> {
        let call = |&v: &Val| Some((self.kind(v), self.aux(v))).filter(|it| it.0 == Kind::Call);
        let last = self.calls.get(calls..)?.last().map(|it| (it.kind, it.aux));
        last.or_else(|| self.pending.get(cells..)?.iter().rev().find_map(call))
    }

    /// The definition that was recurring when the limit of nesting was last met: the innermost call, or the body that holds
    /// the innermost cases.
    pub fn recurred_in(&mut self) -> Option<DefId> {
        let (kind, it) = self.recurring?;
        if kind == Kind::Call {
            return Some(DefId(it));
        }
        let holds = |m: &mut Self, d: DefId| {
            let (row, face, mut seen) = (m.def_row(d), m.face_of(d), Set::default());
            let body = m.open_body(row, face);
            body.is_some_and(|t| {
                !any_node(m.terms, t, &mut seen, |_| false) && seen.contains(&Tm(it))
            })
        };
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        all.retain(|&d| !self.is_an_axiom(d) && holds(self, d));
        all.into_iter().min_by_key(|&d| self.rank(d))
    }

    /// A definition that has been unfolded and whose body names `of`.
    pub fn unfolded_to(&mut self, of: DefId) -> Option<DefId> {
        let names = |m: &mut Self, d: DefId| {
            let (row, face, terms) = (m.def_row(d), m.face_of(d), m.terms);
            let it = |node: Node| matches!(node, Node::Def(d, _) if d == of);
            (m.open_body(row, face)).is_some_and(|t| any_node(terms, t, &mut Set::default(), it))
        };
        let mut all = Vec::from_iter(self.reads.bodies().map(DefId));
        all.retain(|&d| d != of && !self.is_an_axiom(d) && names(self, d));
        all.into_iter().min_by_key(|&d| self.rank(d))
    }

    pub(crate) fn awaits_more(&mut self, v: Val) -> bool {
        let header = self.header(v);
        let held = Lenv::of(self.part(v, 0)).held();
        header.kind() == Kind::Call
            && header.len() <= self.shaped(DefId(header.aux()), held).takes.into()
    }

    fn hand_out(&mut self, v: Val, cells: usize, began: u64) {
        let now = self.meter.spent();
        let (cost, (at, last)) = (now - began, self.last_kept);
        // of a nest of calls that end together not each is kept
        let keep = cost >= WORTH[1] && (now.saturating_sub(at) >= WORTH[1] / 2 || cost >= 2 * last);
        for k in cells..self.pending.len() {
            let it = self.pending[k];
            self.set_cell(it, v);
            if keep && k < cells + 2 * AT_ONCE {
                self.keep(it);
            }
        }
        self.pending.truncate(cells);
        for k in self.outer_calls..self.calls.len() {
            let it = self.calls[k];
            let head = head_of(it.kind, it.aux);
            let known = self.heads.get(head);
            if keep || now - it.began >= WORTH[0] << (known % KEPT / 32) {
                let unmet = (known % KEPT + 1).min(IN_VAIN);
                self.heads.put(head, known & KEPT | REMEMBERED | unmet);
                let key = self.between(it.from, it.to).iter();
                let key = self.make(it.kind, it.kind.tag(), it.aux, it.flags, key);
                self.set_cell(key, v);
                if keep {
                    self.keep(key);
                }
            }
        }
        self.calls.truncate(self.outer_calls);
        if keep {
            self.last_kept = (now, cost);
        }
    }

    /// A call in the last place of a direct run, whose key has been pushed from `from` on: what it came to if that
    /// was kept, else where the key lies now.
    #[inline(always)]
    pub(crate) fn begin_call(
        &mut self,
        kind: Kind,
        aux: u32,
        flags: u64,
        from: usize,
    ) -> Result<usize, Val> {
        let head = self.heads.get(head_of(kind, aux));
        let dear = head % KEPT == IN_VAIN;
        if head & if dear { KEPT } else { KEPT | REMEMBERED } != 0 {
            let known = self.result_of(kind, aux, self.pushed(from), dear);
            if known != Val::NONE {
                self.heads
                    .put(head_of(kind, aux), head & (KEPT | REMEMBERED));
                return Err(known);
            }
        }
        let floor = self.floor;
        if floor < from {
            let key = self.pushed(from);
            self.sp = floor;
            key.iter().for_each(|v| self.push(v));
        }
        if self.calls.len() < self.outer_calls + AT_ONCE {
            let (to, began) = (self.sp, self.meter.spent());
            self.calls.push(Activation {
                kind,
                aux,
                flags,
                from: floor,
                to,
                began,
            });
            self.floor = to;
        }
        Ok(floor)
    }

    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    #[inline(always)]
    fn compute(&mut self, v: Val, mode: Mode) -> Next {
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
                    None => self.apply(on, Args::Values(parts.from(1)), mode),
                }
            }
            kind => {
                self.meter.probe();
                self.tick();
                let on = self.part(v, 0);
                let on = match mode {
                    Mode::Folded if on.waits() => self.step(on),
                    Mode::Direct if kind == Kind::App => on,
                    _ => self.force(on),
                };
                self.replay_next(v, on, mode)
            }
        }
    }

    /// What has not been made for the variable `x`, at arguments, in a direct run.
    #[inline(always)]
    pub(crate) fn recur(&mut self, env: Env, x: u32, args: Args<'h>) -> Next {
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        if sort == ARGUMENT {
            return match self.put_off(cases.payload()) {
                // (nobody reads the slot again if its frame is this drive's own)
                Err((outer, t)) if args.len() == 0 && cases.payload() >= self.base => go(outer, t),
                _ => {
                    let f = self.fetch(env, x);
                    self.apply(f, args, Mode::Direct)
                }
            };
        }
        if sort == CASES {
            let outer = Env {
                top: env.top - 1 - x as usize,
                ..env
            };
            return self.elim_text(outer, Tm(cases.payload() as u32), args, Mode::Direct);
        }
        let on = self.force(self.get(env, x + 1));
        self.elim_on(sort, cases, Run::EMPTY, on, args, Mode::Direct)
    }

    /// The value that a thunk stands for, folded; any other value as it is.
    #[inline(always)]
    pub fn open(&mut self, v: Val) -> Val {
        let v = if v.tag() == Tag::Cell {
            self.open_cell(v)
        } else {
            v
        };
        if v.stale() { self.open_again(v) } else { v }
    }

    fn open_again(&mut self, mut v: Val) -> Val {
        let mut turns = 0;
        while v.stale() {
            let new = self.peek_on(v, &mut turns);
            if new.stale() {
                return new;
            }
            v = if new.tag() == Tag::Cell {
                self.open_cell(new)
            } else {
                new
            };
        }
        v
    }

    pub(crate) fn open_cell(&mut self, mut v: Val) -> Val {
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
                known
            };
            self.sp = mark;
        }
