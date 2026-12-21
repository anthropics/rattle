// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. A call stays folded until its head form is asked for.

use crate::globals::{ConId, DataId, DefId, RecId};
use crate::machine::Machine;
use crate::native::arity;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, Name, Node, Tm};
use crate::value::*;

/// Arguments: texts still to evaluate, or values.
#[derive(Clone, Copy)]
pub(crate) enum Args<'h> {
    Terms(Env, &'h [Tm]),
    Values(Run<'h>),
}

impl<'h> Args<'h> {
    pub(crate) const NONE: Args<'static> = Args::Values(Run::EMPTY);

    #[inline(always)]
    pub(crate) fn len(self) -> usize {
        match self {
            Args::Terms(_, ts) => ts.len(),
            Args::Values(vs) => vs.len(),
        }
    }

    #[inline(always)]
    pub(crate) fn split(self, k: usize) -> (Args<'h>, Args<'h>) {
        match self {
            Args::Terms(env, ts) => (Args::Terms(env, &ts[..k]), Args::Terms(env, &ts[k..])),
            Args::Values(vs) => (Args::Values(vs.to(k)), Args::Values(vs.from(k))),
        }
    }
}

/// How far a term is evaluated.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(crate) enum Mode {
    /// nothing is unfolded or forced
    Folded,
    /// the same, but a hypothesis at arguments is carried out
    Unrolled,
    /// the head form is wanted, so what stands in its way is forced; a call in the last place is handed back folded
    Eager,
    /// the same, but calls are entered at once, and the arguments that they force are forced first
    Direct,
}

/// What an elimination comes to: a value, or a term to go on with. Two words, to be handed back in registers.
#[derive(Clone, Copy)]
pub(crate) struct Next {
    /// the environment's top over the term; 0 for a value
    place: u64,
    /// the value, or the environment's levels and symbols
    word: Val,
}

#[inline(always)]
pub(crate) fn done(v: Val) -> Next {
    Next { place: 0, word: v }
}

#[inline(always)]
pub(crate) fn go(env: Env, t: Tm) -> Next {
    Next {
        place: (env.top as u64) << 32 | u64::from(t.0),
        word: env.lv.word(),
    }
}

impl Next {
    #[inline(always)]
    fn get(self) -> Result<Val, (Env, Tm)> {
        let env = Env {
            top: (self.place >> 32) as usize,
            lv: Lenv::of(self.word),
        };
        if self.place == 0 {
            Ok(self.word)
        } else {
            Err((env, Tm(self.place as u32)))
        }
    }
}

impl<'h> Machine<'h> {
    /// The value of a term, with calls folded.
    #[inline]
    pub fn eval(&mut self, env: Env, t: Tm) -> Val {
        if self.terms.loose(t) == 0 {
            return self.eval_closed(env.lv, t);
        }
        let mark = self.sp;
        let v = self.run(env, t, Mode::Folded);
        self.sp = mark;
        v
    }

    /// The same of what is to be eliminated: a closure at arguments is run once.
    pub(crate) fn principal(&mut self, env: Env, t: Tm) -> Val {
        let closure = |m: &mut Self, f| {
            let f = m.fetch(env, m.terms.var(f)?);
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo).then_some(f)
        };
        let Some((f, args)) = self
            .terms
            .app(t)
            .and_then(|(f, args)| Some((closure(self, f)?, args)))
        else {
            return self.eval(env, t);
        };
        let mark = self.sp;
        self.push(f);
        self.push_args(Args::Terms(env, args));
        let key = self.mk(Kind::Unrolled, 0, self.pushed(mark).iter());
        if self.cell(key) == Val::NONE {
            let next = self.apply(f, Args::Values(self.pushed(mark + 1)), Mode::Folded);
            let v = self.finish(next, Mode::Folded);
            self.set_cell(key, v);
        }
        self.sp = mark;
        self.cell(key)
    }

    /// The same of a closed term, which is kept for the task.
    fn eval_closed(&mut self, lv: Lenv, t: Tm) -> Val {
        let lv = Self::trim(lv, self.terms.flags(t));
        let key = [lv.word().0, t.0.into()];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let mark = self.sp;
                let v = self.run(Env { top: mark, lv }, t, Mode::Folded);
                self.sp = mark;
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    /// A closed term under level arguments and symbols.
    pub fn closed(&mut self, lv: Lenv, t: Tm) -> Val {
        self.eval(Env { top: self.sp, lv }, t)
    }

    #[inline(always)]
    pub(crate) fn finish(&mut self, next: Next, mode: Mode) -> Val {
        next.get().unwrap_or_else(|(env, t)| self.run(env, t, mode))
    }

    #[inline(always)]
    pub(crate) fn push_args(&mut self, args: Args<'h>) {
        match args {
            Args::Terms(env, ts) => {
                for &t in ts {
                    let v = self.later(env, t);
                    self.push(v);
                }
            }
            Args::Values(vs) => {
                for v in vs.0 {
                    self.push(Val(v.get()));
                }
            }
        }
    }

    /// In a direct run: the texts that `strict` names are forced.
    #[inline(always)]
    pub(crate) fn push_strictly(&mut self, args: Args<'h>, mut strict: u32) {
        let Args::Terms(env, ts) = args else {
            return self.push_args(args);
        };
        for &t in ts {
            let v = if strict & 1 == 1 {
                self.strictly(env, t)
            } else {
                self.later(env, t)
            };
            self.push(v);
            strict >>= 1;
        }
    }

    /// The head form; if that is stuck, the folded value, which knows it.
    #[inline(always)]
    pub(crate) fn strictly(&mut self, env: Env, t: Tm) -> Val {
        match self.head(env, t, Mode::Direct) {
            v if v.tag() == Tag::Ne => self.folded_for(env, t, v),
            v => v,
        }
    }

    #[cold]
    fn folded_for(&mut self, env: Env, t: Tm, head: Val) -> Val {
        let folded = self.later(env, t);
        let folded = self.open(folded);
        if folded.waits() && self.cell(folded) == Val::NONE {
            self.set_cell(folded, head);
        }
        folded
    }

    /// The arguments as values, on the stack if they were texts.
    #[inline(always)]
    pub(crate) fn values(&mut self, args: Args<'h>) -> Run<'h> {
        if let Args::Values(vs) = args {
            return vs;
        }
        let from = self.sp;
        self.push_args(args);
        self.pushed(from)
    }

    /// What the reference `t`, written with the levels `ls`, is read under.
    #[inline(always)]
    pub fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
        let lv = Self::trim(lv, self.terms.flags(t));
        let open = lv.levels() != Levels::NONE;
        let levels = if open {
            self.inst_levels(ls, lv.levels())
        } else {
            ls
        };
        Lenv::new(levels, lv.held())
    }

    /// The result may wait. The stack is left as it is.
    pub(crate) fn run(&mut self, mut env: Env, mut t: Tm, mode: Mode) -> Val {
        self.meter.probe();
        let entry = self.sp;
        loop {
            self.tick();
            let next = match self.terms.node(t) {
                Node::Var(x) if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() => {
                    self.recur(env, x, Args::NONE)
                }
                Node::Var(x) => return self.fetch(env, x),
                Node::App(f, args) => match self.terms.node(f) {
                    Node::Def(d, ls) => {
                        let lv = self.lenv_of(env.lv, f, ls);
                        if mode != Mode::Direct {
                            let args = self.values(Args::Terms(env, args));
                            return self.call(d, lv, args);
                        }
                        self.direct_call(d, lv, Run::EMPTY, Args::Terms(env, args))
                    }
                    Node::Var(x)
                        if mode == Mode::Direct && self.get(env, x).as_unmade().is_some() =>
                    {
                        self.recur(env, x, Args::Terms(env, args))
                    }
                    Node::Var(x) => {
                        if mode == Mode::Unrolled
                            && let Some(v) = self.unrolled(env, t)
                        {
                            return v;
                        }
                        let f = self.fetch(env, x);
                        self.apply(f, Args::Terms(env, args), mode)
                    }
                    Node::Elim(.., shared, _) if args.len() == shared as usize => {
                        return self.close(Kind::Cases, env, t);
                    }
                    Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                        self.declared(env, f, args, mode)
                    }
                    Node::App(..) if self.terms.cases(f).is_some() => {
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                    }
                    _ => {
                        let f = match mode {
                            Mode::Direct => self.head(env, f, mode),
                            _ => self.eval(env, f),
                        };
                        self.apply(f, Args::Terms(env, args), mode)
                    }
                },
                Node::Def(d, ls) => {
                    let lv = self.lenv_of(env.lv, t, ls);
                    return self.call(d, lv, Run::EMPTY);
                }
                Node::Let(_, x, body) => {
                    let x = match mode {
                        _ if self.terms.mask(body) & 1 == 0 => Val::NONE,
                        Mode::Direct if self.forced(body, env.lv.held()) & 1 == 1 => {
                            self.strictly(env, x)
                        }
                        _ => self.later(env, x),
                    };
                    if self.terms.rooted(t) {
                        go(self.let_rooted(env, t, body, x, entry), body)
                    } else {
                        env = self.on_top(env, t);
                        go(self.bind(env, x), body)
                    }
                }
                Node::The(_, x) | Node::Both(x, _) => go(env, x),
                Node::Lam(..) => return self.close(Kind::Clo, env, t),
                Node::Con(c, fields) => {
                    let fields = self.values(Args::Terms(env, fields));
                    return self.con(c, fields);
                }
                Node::Rec(labels, fields) => {
                    let fields = self.values(Args::Terms(env, fields));
                    return self.mk(Kind::Rec, labels.0, fields.iter());
                }
                Node::Proj(r, label) => {
                    let r = match mode {
                        Mode::Folded | Mode::Unrolled => self.principal(env, r),
                        _ => self.head(env, r, mode),
                    };
                    return self.proj(r, label);
                }
                Node::Nat(n) => return Val::nat(n),
                Node::Char(c) => return Val::imm(Imm::Char, c.into()),
                Node::Big(_) | Node::Str(_) => return self.literal_text(t),
                Node::Type(l) => return self.universe(l, env.lv.levels()),
                Node::Pi(..) => return self.close(Kind::Pi, env, t),
                Node::RecTy(..) => return self.close(Kind::RecTy, env, t),
                Node::Ext(..) => return self.close(Kind::Ext, env, t),
                Node::Data(..) | Node::Elim(..) | Node::Record(..) | Node::PathCon(..) => {
                    self.declared(env, t, &[], mode)
                }
                Node::Blank(id) => return self.blank_in(env, id, t),
                Node::Moved(inner, at) => {
                    if self.terms.rooted(inner) {
                        self.push(Val::NONE);
                    }
                    self.push_args(Args::Terms(env, at));
                    go(
                        Env {
                            top: self.sp,
                            ..env
                        },
                        inner,
                    )
                }
                Node::Delay(x) => return self.delay(env, x),
                Node::Later(x) => return self.close(Kind::Thunk, env, x),
                _ => return self.eval_cube(env, t),
            };
            match next.get() {
                Ok(v) => return v,
                Err(more) => (env, t) = more,
            }
        }
    }

    pub fn universe(&mut self, l: Level, args: Levels) -> Val {
        let l = if args == Levels::NONE {
            l
        } else {
            self.inst_level(l, args)
        };
        self.universe_at(l)
    }

    /// The type of a reference.
    pub fn def_type(&mut self, d: DefId, lv: Lenv) -> Val {
        let ty = self.type_text(d);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        self.open(thunk)
    }

    /// A reference at arguments, folded.
    pub fn call(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        if !args.is_empty() {
            return self.call_anew(d, lv, args);
        }
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let v = self.call_anew(d, lv, args);
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    /// It holds all its arguments: its body has not been read.
    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        self.meter.probe();
        let row = self.def_row(d);
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
            Kind::Op
        } else if row.op == 0 && self.unfolds_here(row, lv.held()) {
            Kind::Call
        } else {
            Kind::Rigid
        };
        let own = row.sym() | self.lv_bit(lv);
        self.make_of((kind, kind.tag(), d.0), own, [lv.word()], args)
    }

    /// The reference that the body of an alias is, where it has a body.
    fn see_through(&mut self, row: DefRow, lv: Lenv) -> Option<(DefId, Lenv, Option<Val>)> {
        let body = self.enter_body(row, lv.held())?;
        let (reference, star) = referent(self.terms, body)?;
        let (other, ls) = self.terms.def(reference)?;
        self.meter.probe();
        self.tick();
        Some((
            other,
            self.lenv_of(lv, reference, ls),
            star.then_some(Val::STAR),
        ))
    }

    /// A call in the last place of a direct run, at the values `before` and further arguments.
    #[inline(never)]
    pub(crate) fn direct_call(
        &mut self,
        mut d: DefId,
        mut lv: Lenv,
        mut before: Run<'h>,
        mut args: Args<'h>,
    ) -> Next {
        self.meter.probe();
        // (operations nest through here, so that the frame stays small)
        loop {
            let row = &self.behind_aliases(&mut d, &mut lv);
            let (all, takes) = (before.len() + args.len(), usize::from(row.takes));
            if row.op != 0 && all == arity(row.op) {
                return done(self.direct_op(d, row, lv, before, &args));
            }
            let body = if row.op == 0 && all >= takes {
                self.enter_body(*row, lv.held())
            } else {
                None
            };
            if body.is_none() || all == takes {
                return self.whole_call((d, lv), row, body, before, &args);
            }
            let f = self.function_of((d, lv), takes, before, &mut args);
            if !matches!(self.kind(f), Kind::Call | Kind::Rigid) || !self.takes_more(f) {
                return self.apply(f, args, Mode::Direct);
            }
            let parts = self.parts(f);
            (d, lv, before) = (DefId(self.aux(f)), Lenv::of(parts.get(0)), parts.from(1));
        }
    }

    #[inline(never)]
    fn behind_aliases(&mut self, d: &mut DefId, lv: &mut Lenv) -> DefRow {
        let shaped = |m: &mut Self, d, lv: Lenv| match m.def_row(d) {
            row if row.op != 0 => row,
            _ => m.shaped(d, lv.held()),
        };
        let mut row = shaped(self, *d, *lv);
        while row.alias()
            && let Some((other, under, None)) = self.see_through(row, *lv)
        {
            (*d, *lv, row) = (other, under, shaped(self, other, under));
        }
        row
    }

    fn takes_more(&mut self, call: Val) -> bool {
        call.stuck() || self.cell(call) == Val::NONE && self.awaits_more(call)
    }

    /// With no more arguments than the body binds, if there is one.
    #[inline(never)]
    fn whole_call(
        &mut self,
        (d, lv): (DefId, Lenv),
        &row: &DefRow,
        body: Option<Tm>,
        before: Run<'h>,
        &args: &Args<'h>,
    ) -> Next {
        let strict = if body.is_some() {
            self.strict(row, lv.held())
        } else {
            0
        };
        let strict = strict.unbounded_shr(before.len() as u32);
        let mut from = self.sp;
        match args {
            // such a body takes one case: what that does not use is not made
            Args::Terms(env, ts) if body.is_some() && row.chooses() => {
                let aside = |m: &Self, k: usize| {
                    strict.unbounded_shr(k as u32) & 1 == 0
                        && m.terms.var(ts[k]).is_none()
                        && m.terms.loose(ts[k]) > 0
                };
                for (k, &t) in ts.iter().enumerate() {
                    if aside(self, k) {
                        self.put_aside(env, t);
                    }
                }
                let mut at = std::mem::replace(&mut from, self.sp);
                self.frame(lv, [lv.word()].into_iter().chain(before.iter()));
                for k in 0..ts.len() {
                    if aside(self, k) {
                        self.push(Val::unmade_text(ARGUMENT, at));
