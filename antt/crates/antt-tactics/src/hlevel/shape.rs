// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A record as nested pairs, and a data type as the sum of its constructors' fields: the rules that a goal's own shape gives.

use super::leads::DECIDED;
use super::{ALWAYS, EMPTY, LEVELS};
use crate::added::*;
use crate::search::fit::Shaped;
use crate::tc::Tc;
use antt_tree::ids;
use antt_values::globals::{Data, Extension};
use antt_values::{
    Binder, ConId, Cx, DataId, Labels, Lenv, Level, Name, Node, Scope, Sort, Tm, Val, View,
};

/// A data type of two type parameters and two constructors, each with one field of one parameter's type; the constructors' places, by parameter.
pub type Sum = (DataId, [u32; 2]);
type Case = (ConId, Vec<(Name, Tm)>);

#[derive(Default)]
pub struct Cases {
    /// the data types at which a rule on retracts has been tried
    pub met: Vec<DataId>,
    /// the sums of which a listed lemma speaks; `None` until the call has failed without them
    pub sums: Option<Vec<Sum>>,
    /// it has been asked of a data type that it is a set
    pub a_set: bool,
    /// of the data type that was last seen as a sum: whether it is itself one of `sums`, and whether one of them was used
    pub last: (bool, bool),
    /// a record has been seen in halves
    pub halved: bool,
    /// records are to be seen as a row of pairs
    pub in_a_row: bool,
    /// the call's goal ends in a level
    pub a_level: bool,
}

/// One type, with no index, no recursion and no path constructor.
pub fn goes_by_cases(it: &Data) -> bool {
    it.sorts.len() == 1
        && it.info().plain
        && it
            .info()
            .cons
            .iter()
            .all(|c| c.recs.iter().all(Option::is_none))
}

/// The parts of `whole`, which is `n` parts in even halves.
fn parts_of_the_halves<T: Copy>(whole: T, n: usize, half: &mut dyn FnMut(T, usize) -> T) -> Vec<T> {
    let (mut parts, mut left) = (Vec::new(), vec![(whole, n)]);
    while let Some((it, n)) = left.pop() {
        match n {
            1 => parts.push(it),
            _ => left.extend([(half(it, 1), n - n / 2), (half(it, 0), n / 2)]),
        }
    }
    parts
}

/// A type as sums and pairs.
pub trait Shapes {
    fn a_sum(&mut self, d: DataId) -> Option<Sum>;
    fn of_levels(&mut self, which: usize, levels: &[Level]) -> Option<Tm>;
    fn kan(&mut self, cx: Cx, ty: Tm) -> Option<Level>;
    fn pair(&mut self) -> (Labels, [Name; 2]);
    fn lam(&mut self, body: Tm) -> Tm;
    fn index(&mut self, x: usize) -> Tm;
    fn nested(&mut self, parts: &[Tm], types: bool) -> Option<Tm>;
    fn parts_of_the_pairs(&mut self, n: usize) -> Vec<Tm>;
    fn halved(
        &mut self,
        cx: Cx,
        _: (Scope, &[Tm], &[Name]),
        earlier: Vec<Val>,
        n: usize,
    ) -> (Tm, Tm);
    fn summed(
        &mut self,
        cx: Cx,
        _: (Tm, Level),
        cons: &[Case],
        sum: Option<Sum>,
    ) -> Option<(Tm, Level, Tm, Vec<Tm>)>;
    fn as_a_sum(&mut self, cx: Cx, ty: Val, cases: &mut Cases, way: usize) -> Option<[Tm; 4]>;
    fn as_pairs(
        &mut self,
        cx: Cx,
        ty: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Option<[Tm; 4]>>;
    fn by_its_shape(
        &mut self,
        cx: Cx,
        goal: Val,
        cases: &mut Cases,
        way: Option<usize>,
    ) -> Option<Shaped>;
}

/// The arguments of a data type in head form, each at its type. (The type's own term may be the name of a `let`.)
fn arguments_of(tc: &mut Tc, cx: Cx, data: Val) -> Vec<Tm> {
    let (former, args) = tc.m.function(data);
    let each = |(k, it)| {
        let ty = tc.m.along(former, args.to(k), true);
        tc.m.quote_at(cx, it, ty)
    };
    args.iter().enumerate().map(each).collect()
}

impl<'h> Shapes for Tc<'_, 'h> {
    fn a_sum(&mut self, d: DataId) -> Option<Sum> {
        let (it, terms) = (self.m.data(d), self.m.terms);
        (goes_by_cases(it) && it.params.len() == 2 && it.cons.len() == 2).then_some(())?;
        let takes = |param: u32| {
            (0..2).find(|&n| matches!(it.info().cons[n as usize].fields[..], [one] if terms.var(one) == Some(1 - param)))
        };
        Some((d, [takes(0)?, takes(1)?]))
    }

    fn of_levels(&mut self, which: usize, levels: &[Level]) -> Option<Tm> {
        let d = self.built_in(&format!("Prim.Derive.{}", LEVELS[which]))?;
        Some(self.def(d, levels))
    }

    fn kan(&mut self, cx: Cx, ty: Tm) -> Option<Level> {
        if let Ok(Sort::Kan(l)) = self.sort(cx, ty) {
            Some(l)
        } else {
            None
        }
    }

    fn pair(&mut self) -> (Labels, [Name; 2]) {
        let names = ["0", "1"].map(|it| self.m.name(it));
        (self.m.out().labels(&names), names)
    }

    fn lam(&mut self, body: Tm) -> Tm {
        let x = self.m.name("x");
        self.m.out().lam(x, Binder::Term, body)
    }

    fn index(&mut self, x: usize) -> Tm {
        self.m.out().var(x as u32)
    }

    /// As nested pairs, of types or of terms.
    fn nested(&mut self, parts: &[Tm], types: bool) -> Option<Tm> {
        let labels = self.pair().0;
        parts.iter().copied().rev().reduce(|rest, part| {
            let both = [part, rest];
            self.mk(if types {
                Node::RecTy(labels, &both)
            } else {
                Node::Rec(labels, &both)
            })
        })
    }

    /// The parts of the innermost variable, which is nested pairs.
    fn parts_of_the_pairs(&mut self, n: usize) -> Vec<Tm> {
        let ([first, second], mut rest) = (self.pair().1, self.index(0));
        let part = |j| {
            let here = rest;
            rest = self.mk(Node::Proj(here, second));
            if j + 1 == n {
                here
            } else {
                self.mk(Node::Proj(here, first))
            }
        };
        (0..n).map(part).collect()
    }

    /// The next `n` fields as pairs in even halves: the type, and the tuple of the innermost variable's fields.
    fn halved(
        &mut self,
        cx: Cx,
        tele @ (at, fields, names): (Scope, &[Tm], &[Name]),
        mut earlier: Vec<Val>,
        n: usize,
    ) -> (Tm, Tm) {
        self.m.meter.probe();
        if n == 1 {
            let (ty, x) = (
                self.m.eval_with(at, &earlier, fields[earlier.len()]),
                self.index(0),
            );
            return (
                self.m.quote(cx, ty),
                self.mk(Node::Proj(x, names[earlier.len()])),
            );
        }
        let ((labels, halves), first) =
            (self.pair(), self.halved(cx, tele, earlier.clone(), n / 2));
        let of = self.m.eval_in(cx.env, first.0);
        let (under, x) = self.m.assume(cx, of);
        earlier.extend(parts_of_the_halves(x, n / 2, &mut |v, j| {
            self.m.proj(v, halves[j])
        }));
        let second = self.halved(under, tele, earlier, n - n / 2);
        (
            self.mk(Node::RecTy(labels, &[first.0, second.0])),
            self.mk(Node::Rec(labels, &[first.1, second.1])),
        )
    }

    /// The constructors as one type, in even halves: that type, its level, the function from it to `data`, and for each constructor, under its fields, its element.
    fn summed(
        &mut self,
        cx: Cx,
        (data, level): (Tm, Level),
        cons: &[Case],
        sum: Option<Sum>,
    ) -> Option<(Tm, Level, Tm, Vec<Tm>)> {
        self.m.meter.probe();
        let motive = self.m.shift(data, 1);
        let motive = self.lam(motive);
        let (ty, from, methods) = match cons {
            [] => {
                let lemma = self.of_levels(EMPTY, &[])?;
                let says = self.m.type_of_reference(lemma)?;
                let empty = *self.m.terms.app(says)?.1.last()?;
                let Node::Data(d, sort, _) = self.m.node(empty) else {
                    return None;
                };
                let levels = self.m.levels(&[level]);
                let elim = self.m.elim_node(d, sort, levels);
                (empty, self.app(elim, &[motive]), Vec::new())
            }
            [(con, fields)] => {
                let (unit, levels) = (
                    self.m.record_id(self.looks.prim()?.unit),
                    self.m.levels(&[level]),
                );
                let ty = self
                    .nested(&Vec::from_iter(fields.iter().map(|f| f.1)), true)
                    .unwrap_or_else(|| self.m.reference(Node::Record(unit, levels)));
                let (parts, vars) = (
                    self.parts_of_the_pairs(fields.len()),
                    Vec::from_iter((0..fields.len()).rev().map(|x| self.index(x))),
                );
                let (made, none) = (self.mk(Node::Con(*con, &parts)), self.m.out().labels(&[]));
                let tuple = self
                    .nested(&vars, false)
                    .unwrap_or_else(|| self.mk(Node::Rec(none, &[])));
                (ty, self.lam(made), vec![tuple])
            }
            _ => {
