// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that makes values of what is not forced here: as close.rs `later` does.

use super::*;
use crate::close::LIGHT;

impl Lowering<'_, '_> {
    /// An argument of a recursion that applies a hypothesis would, as a thunk, be a new key at each call.
    pub(super) fn unroll(&mut self, b: B, on: B) {
        self.m.meter.probe();
        if let Bind::Term(t, scope) = self.get(b)
            && self.at.fuel > 0
            && let Some((f, args)) = self.m.terms.app(t)
            && args.len() <= MOST
            && let Some(x) = self.m.terms.var(f)
            && let f = self.var(scope, x)
            && let Bind::Hyp {
                cases, con, field, ..
            } = self.get(f)
            && let row = self.m.con_row(con)
            && row.plain.is_some()
        {
            let args = self.of_terms(args, scope);
            args.iter().for_each(|&arg| self.unroll(arg, on));
            let xs = self.values([vec![cases.0, field], args].concat());
            let word = u64::from(row.sort) | u64::from(self.value(on)) << 32;
            let x = self.make(UNROLL, xs.len() as u32, &[word], &xs);
            self.set(b, at(x, Is::Lazy));
            self.sure = false;
        }
    }

    /// As parts of objects and keys.
    pub(super) fn values(&mut self, all: Vec<B>) -> Vec<X> {
        let part = |b| match (self.value(b), self.get(b)) {
            (_, Bind::At(.., came)) => self.taken(came),
            (x, _) => x,
        };
        all.into_iter().map(part).collect()
    }

    /// An operand of this path.
    fn taken(&self, x: X) -> X {
        assert!(x & 1 == 0 || x / 4 % MOST_SLOTS < self.at.depth);
        x
    }

    /// Code that makes the variable's value, if it is not made yet.
    pub(super) fn value(&mut self, b: B) -> X {
        self.m.meter.probe();
        let known = self.get(b);
        let (x, is) = match known {
            Bind::At(x, ..) | Bind::Hyp { made: x @ 1.., .. } => return self.taken(x),
            Bind::Const(v) => return self.constant(v),
            Bind::Term(t, scope) => (
                self.delay(t, scope),
                if is_closure(self.m.terms, t) {
                    Is::Head
                } else {
                    Is::Lazy
                },
            ),
            Bind::Con(c, fields) => {
                let xs = self.values(self.listed(fields));
                let x = if let Some(fields) = self.all_constant(&xs) {
                    let v = self.m.con(c, fields);
                    self.constant(v)
                } else if c.0 == self.m.zero.0 + 1 {
                    self.make(SUC, xs[0], &[c.0.into()], &[])
                } else {
                    self.object(Kind::Con, c.0, 0, &xs)
                };
                (x, Is::Head)
            }
            Bind::Rec(labels, fields) => {
                let xs = self.values(self.listed(fields));
                (self.object(Kind::Rec, labels.0, 0, &xs), Is::Head)
            }
            Bind::Hyp {
                cases,
                whole,
                con,
                field,
                k,
                ..
            } => {
                let (rec, own, cases) = (self.rec(con, k), cases, u64::from(self.value(cases.0)));
                let made = if rec.doms == 0 && rec.indices.is_empty() {
                    let field = self.values(vec![field])[0];
                    self.make(HYP, field, &[cases | u64::from(rec.sort) << 32], &[])
                } else {
                    let whole = self.value(whole);
                    self.make(HYP_OF, whole, &[cases | u64::from(k) << 32], &[])
                };
                let cases = own;
                self.set(
                    b,
                    Bind::Hyp {
                        cases,
                        whole,
                        con,
                        field,
                        k,
                        made,
                    },
                );
                return made;
            }
        };
        let made = match x & 1 {
            0 => Bind::Const(self.named(x)),
            _ => at(x, is),
        };
        self.set(b, made);
        x
    }

    pub(super) fn free_values(&mut self, t: Tm, scope: Scope) -> (Lenv, Vec<X>) {
        let vars = Vec::from_iter(self.m.free(t, false).map(|x| self.var(scope, x)));
        (
            Machine::trim(scope.lv, self.m.terms.flags(t)),
            self.values(vars),
        )
    }

    pub(super) fn close(&mut self, kind: Kind, t: Tm, scope: Scope) -> X {
        let (lv, xs) = self.free_values(t, scope);
        let own = if self.m.terms.flags(t) & READS != 0 {
            SYM
        } else {
