// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluation. A call stays folded until its head form is asked for.

use crate::globals::{ConId, DataId, DefId, RecId};
use crate::machine::Machine;
use crate::native::{LOG2, arity};
use crate::reads::Read;
use crate::shape::{DefRow, is_closure, referent};
use crate::term::{Labels, Level, Levels, MAX_ARGS, Name, Node, Tm};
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
        if self.terms.closed(t) && !cfg!(antt_plain_way) {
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
            (f.tag() == Tag::Lam && m.kind(f) == Kind::Clo && !cfg!(antt_plain_way)).then_some(f)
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
                kept(SYM, v);
                #[cfg(antt_lower_at_once)]
                self.audit(Val::NONE, lv.held(), v);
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
                self.terms.ahead(ts);
                for &t in ts {
                    let v = self.later(env, t);
                    self.push(v);
                }
            }
            Args::Values(vs) => _ = self.frame(Lenv::NONE, vs.iter()),
        }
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
    pub(crate) fn lenv_of(&mut self, lv: Lenv, t: Tm, ls: Levels) -> Lenv {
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
        loop {
            self.tick();
            let next = match self.terms.node(t) {
                Node::Var(x) => return self.fetch(env, x),
                Node::App(f, args) => match self.terms.node(f) {
                    Node::Def(d, ls) => {
                        let (lv, from) = (self.lenv_of(env.lv, f, ls), self.sp);
                        match *args {
                            // an operation's arguments are forced from the left as long as they are numerals
                            [x, y]
                                if mode == Mode::Eager
                                    && (1..LOG2).contains(&self.def_row(d).op) =>
                            {
                                let x = self.head(env, x);
                                self.push(x);
                                let y = match Self::is_literal(x) {
                                    true => self.head(env, y),
                                    false => self.later(env, y),
                                };
                                self.push(y);
                            }
                            _ => self.push_args(Args::Terms(env, args)),
                        }
                        return self.call(d, lv, self.pushed(from));
                    }
                    Node::Var(x) => {
                        if mode == Mode::Unrolled
                            && let Some(v) = self.unrolled(env, t)
                        {
                            return v;
                        }
                        if mode == Mode::Eager
                            && let Some(v) = self.next_step(env, x, args)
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
                    Node::App(..) if let Some((_, indices, _)) = self.terms.cases(f) => {
                        // (at a call that waits its folded value runs nothing, and is shared with all who meet this text)
                        let head = |on| self.terms.app(on).map_or(on, |it| it.0);
                        if let (Mode::Eager, true, Some(&on)) =
                            (mode, self.terms.closed(t), args.get(indices))
                            && self.terms.def(head(on)).is_some()
                            && self.eval(env, on).waits()
                        {
                            return self.eval(env, t);
                        }
                        self.elim_text(env, f, Args::Terms(env, args), mode)
                    }
                    _ => {
                        let f = match mode {
                            Mode::Eager if self.terms.app(f).is_none() => self.head(env, f),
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
                    let x = match self.terms.mask(body) & 1 == 0 && !cfg!(antt_plain_way) {
                        true => Val::NONE,
                        false => self.later(env, x),
                    };
                    env = self.on_top(env, t);
                    go(self.bind(env, x), body)
                }
                Node::The(_, x) => go(env, x),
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
                        _ => self.head(env, r),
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
                Node::Moved(inner, at) => {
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
        Val::imm(Imm::Type, l.0)
    }

    /// The type of a reference.
    pub fn def_type(&mut self, d: DefId, lv: Lenv) -> Val {
        self.reads.note(Read::Text, d.0);
        let ty = self.g.def(d).reference_type(self.terms);
        let thunk = self.later(Env { top: self.sp, lv }, ty);
        self.open(thunk)
    }

    /// A reference at arguments, folded.
    pub fn call(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        if !args.is_empty() || cfg!(antt_plain_way) {
            return self.call_anew(d, lv, args);
        }
        let key = [lv.word().0, 1 << 32 | u64::from(d.0)];
        match Val(self.closed_values.get(key)) {
            Val::NONE => {
                let v = self.call_anew(d, lv, args);
                kept(SYM, v);
                self.closed_values.put(key, v.0);
                v
            }
            known => known,
        }
    }

    fn call_anew(&mut self, d: DefId, lv: Lenv, args: Run<'h>) -> Val {
        self.meter.probe();
        let row = self.def_row(d);
        if row.alias()
            && row.sealed()
            && let Some((d, lv, star)) = self.see_through(row, lv)
        {
            let from = self.sp;
            self.frame(lv, star.into_iter().chain(args.iter()));
            let v = self.call(d, lv, self.pushed(from));
            self.sp = from;
            return v;
        }
        let kind = if row.op != 0 && args.len() >= arity(row.op) {
            if let Some(answer) = self.answer_at_sight(row.op, d, args) {
                return answer;
            }
            Kind::Op
        } else if row.op != 0
            || !self.unfolds(row, lv.held())
                && (row.sealed() || !self.waits(row) && self.reads.has(Read::Body, d.0))
        {
            // (an operation short of arguments is a function, which η makes whole)
            Kind::Rigid
        } else {
            if let Some(answer) = self.method_at_sight(d, row, lv, args) {
                return answer;
            }
            Kind::Call
        };
        if args.len() >> 14 == 0 {
            let (header, like) = (
                Header::new(kind, args.len() + 1, d.0),
                kind.tag() as u64 | row.sym(),
