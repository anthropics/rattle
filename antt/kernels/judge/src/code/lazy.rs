











                            && f.tag() == Tag::Ne
                            && self.m.header(f) == Header::new(Kind::Rigid, 1, self.m.aux(f))
                            known = DefId(self.m.aux(f));
                        && args.len() == takes + 2
                        && args[..takes].iter().all(|&b| self.is_closed(b))
                        cases,
                        con,
                        field,
                        if let Some(f) = self.m.at_hand(self.named(f))
                        k,
                        let f = self.fold(d, lv, args[..takes].to_vec());
                        let k = self.m.place(t, x);
                        lv: scope.lv,
                        made,
                        self.tree(t, scope, LATER + 1 + u64::from(k))
                        top: self.m.sp,
                        whole,
                        {
                        }
                    // a call that is known to give an operation, as a method of an instance does
                    _ => {
                    b,
                    Bind::Hyp {
                    Bind::Hyp { .. } => self.close(Kind::Thunk, t, scope),
                    Bind::Term(u, _) if is_closure(terms, u) => self.close(Kind::Thunk, t, scope),
                    Env {
                    if self.m.reads.has(Read::Body, d.0)
                    Is::Head
                    Is::Lazy
                    let (lv, args) = (self.m.lenv_of(scope.lv, f, ls), self.of_terms(xs, scope));
                    let (takes, mut known) = (self.m.def_row(d).takes.into(), d);
                    let field = self.values(vec![field])[0];
                    let v = self.m.con(c, fields);
                    let whole = self.value(whole);
                    return self.values(vec![field])[0];
                    self.constant(v)
                    self.fold_as(d, lv, args, known)
                    self.make(HYP, field, &[cases | u64::from(rec.sort) << 32], &[])
                    self.make(HYP_OF, whole, &[cases | u64::from(k) << 32], &[])
                    self.make(SUC, xs[0], &[c.0.into()], &[])
                    self.object(Kind::Con, c.0, 0, &xs)
                    self.value(r);
                    t,
                    {
                    }
                    }
                    },
                    },
                (self.object(Kind::Rec, labels.0, 0, &xs), Is::Head)
                (x, Is::Head)
                );
                );
                ..
                _ => self.close(Kind::Thunk, t, scope),
                cases,
                cases, con, field, ..
                con,
                field,
                if is_closure(self.m.terms, t) {
                if let Bind::Term(..) = self.get(r) {
                if let Some(field) = self.field(r, label) {
                k,
                let (rec, own, cases) = (self.rec(con, k), cases, u64::from(self.value(cases.0)));
                let b = self.fresh(Bind::Con(c, fields));
                let b = self.fresh(Bind::Rec(labels, fields));
                let b = self.var(scope, x);
                let cases = own;
                let f = self.var(scope, x);
                let fields = self.list(fields);
                let fields = self.list(fields);
                let fields = self.of_terms(xs, scope);
                let fields = self.of_terms(xs, scope);
                let made = if rec.doms == 0 && rec.indices.is_empty() {
                let r = self.var(scope, x);
                let v = self.m.later(
                let x = if let Some(fields) = self.all_constant(&xs) {
                let x = self.value(r);
                let xs = self.values(self.listed(fields));
                let xs = self.values(self.listed(fields));
                match self.get(f) {
                Node::Data(..) | Node::Record(..) | Node::Elim(..) => self.tree(t, scope, EVAL),
                Node::Def(d, ls) => {
                return made;
                self.constant(v)
                self.delay(t, scope),
                self.make(PICK, x, &[label.0.into(), 0], &[])
                self.set(
                self.tree(t, scope, LATER)
                self.value(b)
                self.value(b)
                self.values(vec![b])[0]
                whole,
                }
                }
                }
                }
                } else if c.0 == self.m.zero.0 + 1 {
                } else {
                } else {
                } else {
                },
                };
                };
            && args.len() <= MOST
            && let Bind::Hyp {
            && let f = self.var(scope, x)
            && let row = self.m.con_row(con)
            && let Some((f, args)) = self.m.terms.app(t)
            && let Some(x) = self.m.terms.var(f)
            && row.plain.is_some()
            && self.at.fuel > 0
            && self.m.reads.has(Read::Native, known.0)
            &[u64::from(t.0) | how << 32, lv.word().0],
            &xs,
            (_, Bind::At(.., came)) => self.taken(came),
            (x, _) => x,
            ),
            0
            0 => Bind::Const(self.named(x)),
            _ => at(x, is),
            _ => self.tree(t, scope, LATER),
            _ if terms.closed(t) && terms.flags(t) & DIM == 0 => {
            args.iter().for_each(|&arg| self.unroll(arg, on));
            Bind::At(x, ..) | Bind::Hyp { made: x @ 1.., .. } => return self.taken(x),
            Bind::Con(c, fields) => {
            Bind::Const(v) => return self.constant(v),
            Bind::Hyp {
            Bind::Rec(labels, fields) => {
            Bind::Term(t, scope) => (
            let (to, past) = (self.at.depth.into(), 5 + xs.len().div_ceil(2) as u64);
            let (x, y) = (self.value(x), self.value(y));
            let args = self.of_terms(args, scope);
            let from = self.m.sp;
            let v = self.m.call(d, lv, args);
            let word = u64::from(row.sort) | u64::from(self.value(on)) << 32;
            let word = u64::from(y) | (SOON | past << 8) << 32;
            let x = self.make(UNROLL, xs.len() as u32, &[word], &xs);
            let xs = self.values([vec![cases.0, field], args].concat());
            Machine::trim(scope.lv, self.m.terms.flags(t)),
            node if runs(node) && terms.weight(t) > LIGHT => self.close(Kind::Thunk, t, scope),
            Node::App(..) if is_closure(terms, t) => self.close(Kind::Cases, t, scope),
            Node::App(f, _) if let Some(x) = terms.var(f) => {
            Node::App(f, _) if matches!(terms.node(f), Node::Elim(..)) => {
            Node::App(f, xs) if light => match terms.node(f) {
            Node::Con(c, xs) if light => {
            Node::Lam(..) => self.close(Kind::Clo, t, scope),
            Node::Let(..) | Node::Proj(..) => self.close(Kind::Thunk, t, scope),
            Node::Pi(..) => self.close(Kind::Pi, t, scope),
            Node::Proj(r, label) if let Some(x) = terms.var(r) => {
            Node::Rec(labels, xs) if light => {
            Node::RecTy(..) => self.close(Kind::RecTy, t, scope),
            Node::The(_, x) => self.delay(x, scope),
            Node::Var(x) => {
            return self.constant(v);
            self.emit(NATIVE + u64::from(op), to, x, &[word], &[]);
            self.m.raise_sp(from + args.len());
            self.m.sp = from;
            self.set(b, at(x, Is::Lazy));
            self.sure = false;
            self.values(vars),
            SYM
            TREE,
            xs.len() as u32,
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
            } = self.get(f)
            } => {
            },
        (
        )
        )
        all.into_iter().map(part).collect()
        assert!(x & 1 == 0 || x / 4 % MOST_SLOTS < self.at.depth);
        if let (1..LOG2, &[.., x, y]) = (op, &args[..])
        if let Bind::Term(t, scope) = self.get(b)
        if let Some(args) = self.all_constant(&xs) {
        let (lv, xs) = self.free_values(t, scope);
        let (lv, xs) = self.free_values(t, scope);
        let (x, is) = match known {
        let (xs, op) = (self.values(args.clone()), self.m.def_row(known).op);
        let known = self.get(b);
        let light = terms.weight(t) <= LIGHT && self.at.depth <= MANY_SLOTS && self.at.fuel > 0;
        let made = match x & 1 {
        let own = if self.m.terms.flags(t) & READS != 0 {
        let part = |b| match (self.value(b), self.get(b)) {
        let terms = self.m.terms;
        let vars = Vec::from_iter(self.m.free(t, false).map(|x| self.var(scope, x)));
        let xs = [vec![self.constant(lv.word())], xs].concat();
        match terms.node(t) {
        self.at.fuel = self.at.fuel.saturating_sub(1);
        self.fold_as(d, lv, args, d)
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.make(
        self.make(FOLD, xs.len() as u32, &[d.0.into(), lv.word().0], &xs)
        self.object(kind, t.0, own, &xs)
        self.set(b, made);
        x
        x
        {
        {
        }
        }
        }
        }
        } else {
        };
        };
        };
        };
    /// `known`: if that is an operation, the call comes to it at its last two arguments.
    /// An argument of a recursion that applies a hypothesis would, as a thunk, be a new key at each call.
    /// An operand of this path.
    /// As `later`.
    /// As parts of objects and keys.
    /// Code that makes the variable's value, if it is not made yet.
    fn fold_as(&mut self, d: DefId, lv: Lenv, args: Vec<B>, known: DefId) -> X {
    fn taken(&self, x: X) -> X {
    pub(super) fn close(&mut self, kind: Kind, t: Tm, scope: Scope) -> X {
    pub(super) fn delay(&mut self, t: Tm, scope: Scope) -> X {
    pub(super) fn fold(&mut self, d: DefId, lv: Lenv, args: Vec<B>) -> X {
    pub(super) fn free_values(&mut self, t: Tm, scope: Scope) -> (Lenv, Vec<X>) {
    pub(super) fn tree(&mut self, t: Tm, scope: Scope, how: u64) -> X {
    pub(super) fn unroll(&mut self, b: B, on: B) {
    pub(super) fn value(&mut self, b: B) -> X {
    pub(super) fn values(&mut self, all: Vec<B>) -> Vec<X> {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Code that makes values of what is not forced here: as close.rs `later` does.
impl Lowering<'_, '_> {
use crate::close::LIGHT;
use super::*;
}
