






























                                &self.g.data(row.data).info().cons[row.at as usize],
                                cases,
                                fields,
                                k,
                                row.data,
                                Val::unmade(cases, row.sort)
                            ),
                            _ => self.hypothesis(
                            cases = self.close(Kind::Cases, env, text);
                            cases = self.close(Kind::Cases, env, text);
                            Ok(_) if row.sort < 4 && !cfg!(antt_plain_way) => {
                            }
                        hypothesis = match info {
                        if cases == Val::NONE && takes > fields.len() {
                        if cases == Val::NONE {
                        self.eval(env, f)
                        }
                        }
                        };
                    [cases].into_iter().chain(indices.iter()),
                    _ => self.force(on),
                    if mask >> left.min(63) & 1 == 1 {
                    Kind::Elim,
                    left -= 1;
                    let mark = self.sp;
                    let mut hypothesis = Val::NONE;
                    let next = self.force_cube(v);
                    Mode::Folded if on.waits() => self.step(on),
                    None => self.apply_now(on, Args::Values(parts.from(1)), mode),
                    on,
                    return self.apply(f, all, mode);
                    self.force(on)
                    self.open(on)
                    self.push(hypothesis);
                    self.set_cell(v, next);
                    self.sp = mark;
                    Some(label) => done(self.proj(on, Name(label))),
                    sort,
                    |(env, f, _)| {
                    |f| f,
                    |info| info.recs[k].is_some(),
                    |recs| recs >> k.min(31) & 1 == 1 && k < 32,
                    }
                    },
                (self.sp, self.unrolling, self.r, self.conv.grounding) = before;
                ) {
                ),
                );
                1 => self.head(env, arg),
                [cases].into_iter().chain(indices.iter()),
                _ => self.tried(env, arg),
                Args::NONE,
                break;
                c,
                failed + u32::from(value.is_none()),
                false => self.elim_cube(sort, cases, indices, on),
                fields,
                fields.get(k),
                go(env, t)
                head,
                header.aux(),
                if info.map_or_else(
                if rest.len() == 0 {
                if self.cell(v) == Val::NONE {
                Kind::Elim,
                known
                left -= 1;
                let (env, t) = self.enter(v);
                let (on, parts) = (self.part(v, 0), self.parts(v));
                let all = Args::Values(self.pushed(from));
                let cases = self.close(Kind::Cases, env, head);
                let f = other.map_or_else(
                let f = self.finish(next, mode);
                let from = self.sp;
                let hypothesis = self.hypothesis(cases, d, info, fields, k);
                let info = info();
                let next = self.apply(f, all, mode);
                let next = self.compute(v, Mode::Folded);
                let on = if mode == Mode::Folded {
                let on = match mode {
                let on = self.part(v, 0);
                match self.aux(v).checked_sub(1) {
                mode,
                mode,
                None
                on,
                parts.from(2),
                parts.get(1),
                rec.sort,
                rest,
                return self.apply(cases, args, mode);
                return self.apply(f, rest, mode);
                return self.cell(v);
                self.finish(next, Mode::Folded)
                self.meter.probe();
                self.meter.probe();
                self.meter.tick(u64::from(self.pending.len() > first + 16));
                self.pending.truncate(cells);
                self.push(field);
                self.push(hypothesis);
                self.push_fields(cases, row.data, info, fields);
                self.replay_next(v, on, mode)
                self.tick();
                self.tick();
                Shared::Text(here, shared),
                spent + self.meter.spent() - began,
                true => self.mk_frame(
                unreachable!()
                unreachable!()
                v = known;
                Val::NONE,
                }
                }
                }
                }
                } else {
                };
                };
            )
            ),
            );
            );
            ..env
            .ends(on)
            .then(|| self.strict_in_cases(t, lv, args.len()).0)
            _ => done(self.replay_cube(frame, on)),
            _ => None,
            _ => self.head(inner, texts[indices]),
            _ => {
            _ => {
            _ => {}
            all,
            Args::Terms(inner, texts) if texts.len() > indices => (inner, texts),
            c,
            cases
            cases,
            Err(_) => {
            Err(payload) if !payload.downcast_ref().is_some_and(ends_it) => resume_unwind(payload),
            f = body;
            false => self.mk(Kind::Con, c.0, fields.iter()),
            fields,
            fields.iter().for_each(|v| self.push(v));
            for (k, field) in fields.iter().enumerate() {
            found => found.unwrap_or(0),
            head(self).and_then(|(x, args)| Some((x, args, self.get(env, x).as_unmade()?)))
            if info.recs[k].is_some() {
            if known != Val::NONE && known.tag() != Tag::Cell {
            Kind::App => self.apply(on, Args::Values(parts.from(1)), mode),
            Kind::Call => self.unfold(v, mode),
            Kind::Coe | Kind::HCom | Kind::TCoe => {
            Kind::Elim => self.elim_on(
            Kind::ElimPart,
            Kind::Moved | Kind::Coe | Kind::HCom | Kind::TCoe => done(self.force_cube(v)),
            Kind::Op => self.operate(v, mode),
            Kind::Proj => done(self.proj(on, Name(header.aux()))),
            Kind::Put => {
            Kind::Thunk => {
            Kind::Thunk | Kind::Moved | Kind::Put => return self.open(v),
            left = lams;
            let (_, shared) = self.terms.app(t).expect("cases");
            let (c, fields) = self.as_con(on).expect("a constructor");
            let (env, t) = self.enter(cases);
            let (env, t) = self.enter(cases);
            let (env, t) = self.enter(v);
            let (mask, info) = (self.terms.mask(inner), row.plain.ok_or_else(info));
            let e = self.eval(env, e);
            let here = self.on_top(env, head);
            let hypothesis = self.mk_frame(Kind::Elim, sort, all.get(1), [all.get(0)]);
            let indices = self.values(Args::Terms(env, &rec.indices));
            let known = self.at_hand(v);
            let known = self.cell(v);
            let mark = self.sp;
            let next = self.apply(e, Args::Terms(env, shared), Mode::Folded);
            let next = self.elim_on(sort, cases, Run::EMPTY, on, rest, Mode::Unrolled);
            let Node::App(e, shared) = self.terms.node(t) else {
            let Node::Lam(_, body) = self.terms.node(f) else {
            let other = self.elim_part(part, Some(sort as u32));
            let outer = std::mem::take(&mut self.unrolling);
            let rest = Args::Values(rest);
            let v = match on.neutral() {
            let v = match strict.unbounded_shr(k) & 1 {
            let v = self.finish(next, Mode::Unrolled);
            let v = self.tried(env, arg);
            let v = self.unrolled(env, t).unwrap_or_else(|| self.later(env, t));
            let value = self.eval(env, t);
            mode,
            Mode::Folded | Mode::Unrolled => self.principal(inner, texts[indices]),
            Ok((env, f, (lams, inner))) if lams as usize >= takes => (env, f, lams, inner),
            Ok(value) => Some(value),
            other => {
            part.flags() & SYM,
            rest,
            return go(env, inner);
            return known;
            return None;
            return None;
            return numeral;
            return part;
            return self.apply(v, rest, mode);
            return self.iota(
            return self.iota(Shared::Text(env, shared), t, cases, c, fields, rest, mode);
            return self.later(env, t);
            return self.mk_frame(Kind::Elim, rec.sort, fields.get(k), [cases]);
            return self.open(v);
            return v;
            return Val(self.stepped(v).get());
            self.aux(part),
            self.eval(env, rec.hypothesis)
            self.finish(next, Mode::Folded)
            self.mk_frame(
            self.mk_frame(Kind::App, 0, hypothesis, all.from(2).iter())
            self.open_cell(v)
            self.pending.push(v);
            self.push(field);
            self.push(other);
            self.push(v);
            self.push(v);
            self.push(v);
            self.set_cell(key, v);
            self.set_cell(v, value);
            self.slot(at).set(known.unwrap_or(v).0);
            self.sp = mark;
            self.sp = mark;
            self.unrolled = (
            self.unrolling = outer;
            Shared::Text(..) => self.owner(text),
            Shared::Text(env, shared) => Ok((env, shared[row.method as usize])),
            Shared::Values(_) => DataId(self.aux(cases)),
            Shared::Values(self.parts(cases).from(2)),
            Shared::Values(shared) => Err(shared.get(row.method as usize)),
            Some(APPLIES) => self.forced_by_held(cases, args.len()),
            Tag::Con => Some((ConId(self.aux(v)), self.parts(v))),
            Tag::Con0 => Some((ConId(v.payload() as u32), Run::EMPTY)),
            Tag::Lam,
            Tag::Nat | Tag::Lit | Tag::Imm => Some(self.peel(v)),
            Tm(0),
            top: self.sp,
            true => Val::con0(c.0),
            v
            v = if known == Val::NONE {
            value = self.trial(work, |m| m.unroll(sort, mark));
            |&v: &Val| (v.tag() == Tag::Con && self.header(v).len() == 1).then(|| self.part(v, 0));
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
            } else {
            };
            };
            };
            };
            };
        #[cfg(antt_lower_at_once)]
        &mut self,
        &mut self,
        &mut self,
        (first..self.pending.len()).for_each(|k| self.set_cell(self.pending[k], v));
        )
        )
        // The method's λs take the fields in this frame. A hypothesis is made when it is used.
        // trials take no more than four times the other work, and one that fails doubles the next
        assert!(!form.waits());
        assert!(row.data == owner, "a constructor of the declaration");
        c: ConId,
        cases: Val,
        cases: Val,
        d: DataId,
        else {
        fields: Run<'h>,
        fields: Run<'h>,
        for &arg in args {
        for &t in ts {
        for (at, v) in (mark..).zip(all.iter()) {
        for (k, &arg) in (0..).zip(args) {
        for (k, field) in fields.iter().enumerate() {
        for _ in 0..takes {
        for sort in 0..data.sorts.len() * usize::from(rec.doms > 0) {
        form
        if !self.recurs_at(on) {
        if !v.waits() {
        if due && spent + work <= 4 * (began - spent + TRIAL) {
        if known != Val::NONE && !known.waits() {
        if left == 0 && rest.len() == 0 {
        if let Some(numeral) = self.fold(c, fields) {
        if matches!(on.tag(), Tag::Con0 | Tag::Con | Tag::Nat) {
        if rec.doms == 0 && rec.indices.is_empty() {
        if self.cell(key) == Val::NONE {
        if self.cell(v) == Val::NONE {
        if self.kind(cases) == Kind::Cases {
        if self.stepped(v).get() != Val::NONE.0 {
        if self.unrolling == UNROLLED {
        if takes == fields.len() {
        if v.tag() != Tag::Cell || self.kind(v) != Kind::Thunk {
        if v.tag() == Tag::Cell {
        indices: Run<'h>,
        info: &'h ConInfo,
        k: usize,
        kept(v.flags(), next);
        last.is_some_and(|v| matches!(v.tag(), Tag::Nat | Tag::Con0))
        let (began, (spent, failed)) = (self.meter.spent(), self.unrolled);
        let (cases, rest) = (self.pushed(mark).get(0), self.pushed(mark + 2));
        let (cases, sort) = self.get(env, x).as_unmade()?;
        let (cases, sort) = self.get(env, x).as_unmade()?;
        let (cells, trial) = (self.pending.len(), self.meter.set_aside(work));
        let (data, mark) = (self.data_decl(d), self.sp);
        let (env, f, lams, inner) = match text_of.map(|(env, f)| (env, f, self.terms.lams(f))) {
        let (f, args) = self.terms.app(t)?;
        let (header, parts) = (self.header(frame), self.parts(frame));
        let (inner, texts) = match args {
        let (mark, first) = (self.sp, self.pending.len());
        let (on, rest) = (self.open(on), args.split(indices + 1).1);
        let (parts, Some(sort)) = (self.parts(part), sort) else {
        let (sort, indices, shared) = self.terms.cases(head).expect("cases");
        let (t, lv) = (Tm(self.aux(cases)), Lenv::of(self.part(cases, 0)));
        let (work, all) = (TRIAL << failed.min(40), self.pushed(mark));
        let all = front.into_iter().chain(parts.from(2).iter());
        let before = (self.sp, self.unrolling, self.r, self.conv.grounding);
        let below =
        let cases = self.close(Kind::Cases, env, head);
        let cut = self.meter.take_back(trial);
        let ends_it = |limit: &Limit| cut && *limit == Limit::Steps;
        let env = Env {
        let env = self.frame(lv, fields.iter());
        let form = self.execute(v);
        let forms = catch_unwind(AssertUnwindSafe(|| what(self)));
        let from = self.sp;
        let front = [parts.get(0), Val::nat(sort.into())];
        let head = |m: &Self| Some((m.terms.var(m.terms.app(t)?.0)?, m.terms.app(t)?.1));
        let hypothesis = self.mk_frame(Kind::Elim, sort, on, [cases]);
        let indices = self.values(args.split(indices).0);
        let info = || &self.g.data(row.data).info().cons[row.at as usize];
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        let known = self.cell(v);
        let last = std::iter::successors(Some(on), below).take(64).last();
        let lv = Lenv::of(self.part(part, 0));
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mut f = f;
        let mut left = lams - row.takes;
        let mut value = None;
        let next = self.compute(v, Mode::Folded);
        let next = self.elim_on(sort, cases, indices, on, Args::NONE, Mode::Folded);
        let next = self.finish(next, Mode::Folded);
        let next = self.replay_next(frame, on, Mode::Folded);
        let on = match mode {
        let on = self.force(self.get(env, x + 1));
        let on = self.force(self.pushed(mark).get(1));
        let on = self.open(on);
        let owner = match shared {
        let part = if self.kind(cases) == Kind::Cases {
        let part = self.elim_part(cases, None);
        let rec = info.recs[k].as_ref().expect("a recursive field");
        let row = self.con_row(c);
        let Some((c, fields)) = self.as_con(on) else {
        let Some((x, args, (cases, sort))) =
        let strict = match self
        let takes = row.takes as usize;
        let text_of = match shared {
        let v = if rec.doms > 0 {
        let v = self.finish(next, Mode::Folded);
        let v = self.finish(next, Mode::Folded);
        let v = self.run(env, t, Mode::Eager);
        let v = self.try_unroll(sort, mark, true);
        let x = self.terms.var(f)?;
        match fields.is_empty() {
        match forms {
        match header.kind() {
        match self.kind(v) {
        match self.kind(v) {
        match v.tag() {
        matches!(self.kind(cell), Kind::Thunk | Kind::Put) && self.cell(cell) == Val::NONE
        mode: Mode,
        mode: Mode,
        mut cases: Val,
        next
        on: Val,
        rest: Args<'h>,
        rest: Args<'h>,
        self.audit(v, crate::held::Held::NONE, next);
        self.beta(env, f, rest, mode)
        self.cell(key)
        self.cell(v)
        self.elim_on(sort, cases, indices, on, rest, mode)
        self.force(v)
        self.frame(Lenv::NONE, [cases, self.get(env, x + 1)]);
        self.frame(Lenv::NONE, [cases, self.get(env, x + 1)]);
        self.frame(lv, self.parts(part).from(2).to(data.params.len()).iter());
        self.iota(
        self.make(
        self.meter.many(takes - fields.len());
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.words(fields.len());
        self.pending.truncate(first);
        self.push_unrolled(env, args);
        self.slot(mark + 1).set(on.0);
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.stepped(v).set(next.0);
        self.unrolling += 1;
        self.unrolling += 1;
        self.unrolling -= 1;
        self.unrolling -= 1;
        shared: Shared<'h>,
        Some(self.mk_frame(Kind::App, 0, hypothesis, self.pushed(from).iter()))
        Some(self.unroll(sort, mark))
        sort: u32,
        text: Tm,
        v
        v
        v
        v
        v
        value.unwrap_or_else(|| {
        while v.tag() == Tag::Cell && matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put)
        {
        {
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
        } else {
        } else {
        } else {
        } else {
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    ) -> Next {
    ) -> Next {
    ) -> Val {
    /// `head` is an eliminator at its shared arguments.
    /// A cell that stands for a value which no one has asked for yet.
    /// Arguments of a recursion. One that applies a hypothesis would, as a thunk, be a new key at each call.
    /// If `t` applies a hypothesis, and a trial is due and ends: its value, with calls folded.
    /// If `x` is a hypothesis whose field's constructor recurs: the application, with its arguments as code makes them.
    /// Is it a numeral, or a short run of constructors of one field that is seen to end?
    /// One step toward the head form of a value that waits.
    /// Pushes the fields, each recursive one followed by its hypothesis.
    /// The constructor and the fields of a head form, a literal too.
    /// The declaration and levels of a `Cases` or an `ElimPart`, and its arguments as an `ElimPart` of this sort.
    /// The elimination `frame`, made on `on` in place of its part 0.
    /// The eliminator at the recursive field `k`, put off.
    /// The eliminator of this sort at all its arguments.
    /// The head form of a term's value.
    /// The head form. A literal stays as it is: `peel` takes a constructor off it.
    /// The method of constructor `c` at its fields and hypotheses. `cases` is `NONE` until it is made from `text`.
    /// The same of cases, field and arguments, which have been pushed from `mark` on, or else their application.
    /// The value that a thunk stands for, folded; any other value as it is.
    /// What a thunk's text gives, which may be put off in its turn; any other value opened.
    /// What an evaluation gives, if it takes no more than so much work. What was finished on the way stays in its cells.
    /// What waits, taken further: by one unfolding if `mode` is `Folded`.
    fn iota(
    fn open_cell(&mut self, mut v: Val) -> Val {
    fn push_unrolled(&mut self, env: Env, ts: &'h [Tm]) {
    fn replay_next(&mut self, frame: Val, on: Val, mode: Mode) -> Next {
    fn tried(&mut self, env: Env, t: Tm) -> Val {
    fn unroll(&mut self, sort: u32, mark: usize) -> Val {
    pub fn as_con(&mut self, v: Val) -> Option<(ConId, Run<'h>)> {
    pub fn con(&mut self, c: ConId, fields: Run<'h>) -> Val {
    pub fn elim(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
    pub fn elim_part(&mut self, cases: Val, sort: Option<u32>) -> Val {
    pub fn force(&mut self, v: Val) -> Val {
    pub fn open(&mut self, v: Val) -> Val {
    pub fn push_fields(&mut self, cases: Val, d: DataId, info: &'h ConInfo, fields: Run<'h>) {
    pub fn replay(&mut self, frame: Val, on: Val) -> Val {
    pub fn step(&mut self, v: Val) -> Val {
    pub(crate) fn compute(&mut self, v: Val, mode: Mode) -> Next {
    pub(crate) fn elim_on(
    pub(crate) fn elim_text(&mut self, env: Env, head: Tm, args: Args<'h>, mode: Mode) -> Next {
    pub(crate) fn ends(&self, on: Val) -> bool {
    pub(crate) fn head(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn hypothesis(
    pub(crate) fn is_put_off(&self, cell: Val) -> bool {
    pub(crate) fn next_step(&mut self, env: Env, x: u32, args: &'h [Tm]) -> Option<Val> {
    pub(crate) fn trial<T>(&mut self, work: u64, what: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn try_unroll(&mut self, sort: u32, mark: usize, due: bool) -> Val {
    pub(crate) fn uncover(&mut self, v: Val) -> Val {
    pub(crate) fn unrolled(&mut self, env: Env, t: Tm) -> Option<Val> {
    Text(Env, &'h [Tm]),
    Values(Run<'h>),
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
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Head forms: forcing what waits, one step of unfolding, and the eliminator's rule at constructors.
/// An eliminator's parameters, motives and methods: a text in its environment, or values.
/// And how much work that may take at first.
/// How many hypotheses are carried out one inside the other, before it is known that they are needed.
const TRIAL: u64 = 1 << 13;
const UNROLLED: u32 = 1 << 17;
enum Shared<'h> {
impl<'h> Machine<'h> {
use crate::data::ConInfo;
use crate::eval::{Args, Mode, Next, done, go};
use crate::globals::{ConId, DataId};
use crate::limit::Limit;
use crate::machine::Machine;
use crate::shape::APPLIES;
use crate::term::{Name, Node, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
}
}
