// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plain data type is a set, and has decidable equality, if its fields do.

use super::Gen;
use super::text::*;
use crate::Res;
use antt_tree::rows::Derived;
use antt_values::globals::Field;
use antt_values::{ConId, DataId, Level, Node};
use std::rc::Rc;

/// The code of a constructor: its type, and that of its external fields with the family of the others over it.
#[derive(Clone, Copy)]
struct Leaf {
    code: V,
    pair: Option<(V, V, Level, V)>,
}

/// The codes of some constructors, as a balanced sum.
enum Sum {
    One(usize, Leaf),
    Two(V, Box<[Sum; 2]>),
}

impl Sum {
    fn code(&self) -> E {
        match self {
            Sum::One(_, Leaf { code, .. }) | Sum::Two(code, _) => var(*code),
        }
    }

    /// The first of its constructors, which stand in order.
    fn first(&self) -> usize {
        match self {
            Sum::One(it, _) => *it,
            Sum::Two(_, both) => both[0].first(),
        }
    }
}

struct Words {
    or: DataId,
    sets: bool,
    /// the premises, by constructor
    given: Vec<(usize, V, Level)>,
    lets: Vec<(V, E, E)>,
}

fn one_or(mut all: Vec<E>, many: impl FnOnce(Vec<E>) -> E) -> E {
    if all.len() == 1 {
        all.remove(0)
    } else {
        many(all)
    }
}

impl Gen<'_, '_, '_> {
    fn lemma(&mut self, w: &Words, [set, discrete]: [&str; 2], levels: &[Level]) -> E {
        let name = format!("Prim.{}", if w.sets { set } else { discrete });
        self.def(self.el.looks.built_in(&name).expect("a lemma"), levels)
    }

    fn places(&self, c: usize, external: bool) -> Vec<usize> {
        let all = self.data.cons[c].fields.iter().enumerate();
        all.filter(|it| matches!(it.1, Field::Ext(_)) == external)
            .map(|it| it.0)
            .collect()
    }

    /// The fields, where the external ones are parts of `e` and the others of `r`.
    fn taken_apart(&self, c: usize, e: &E, r: &E) -> Vec<E> {
        let (external, mut next) = (self.places(c, true).len(), [0, 0]);
        let each = |f: &Field| {
            let k = usize::from(matches!(f, Field::Rec { .. }));
            next[k] += 1;
            if k == 0 && external == 1 {
                e.clone()
            } else {
                proj([e, r][k], next[k] - 1)
            }
        };
        self.data.cons[c].fields.iter().map(each).collect()
    }

    fn external_type(&mut self, c: usize) -> E {
        let xs = self.field_vars(c);
        let all = self.field_tele(c, &xs);
        let mut tele = Tele::from_iter(self.places(c, true).into_iter().map(|k| all[k].clone()));
        if tele.len() == 1 {
            tele.remove(0).1
        } else {
            Rc::new(X::Times(tele))
        }
    }

    fn named(&mut self, w: &mut Words, ty: E, value: E) -> V {
        let x = self.v("x");
        w.lets.push((x, ty, value));
        x
    }

    fn sum(&mut self, w: &mut Words, cons: &[usize]) -> Sum {
        self.el.m.meter.probe();
        let (l, types) = (self.data.universe, self.universe(self.data.universe));
        let &[c] = cons else {
            let (left, right) = cons.split_at(cons.len() / 2);
            let (both, levels) = (
                [self.sum(w, left), self.sum(w, right)],
                self.el.m.levels(&[l]),
            );
            let or = closed(self.el.m.reference(Node::Data(w.or, 0, levels)));
            let code = self.named(w, types, app(&or, both.iter().map(Sum::code)));
            return Sum::Two(code, Box::new(both));
        };
        let e = self.v("e");
        let env = self.env(c, &self.taken_apart(c, &var(e), &var(e)));
        let rest = Tele::from_iter(
            self.places(c, false)
                .into_iter()
                .map(|k| (self.v("_"), self.field_type(c, k, &env))),
        );
        let rest = if rest.is_empty() {
            self.unit(l)
        } else {
            Rc::new(X::Times(rest))
        };
        let Some(&(_, premise, level)) = w.given.iter().find(|it| it.0 == c) else {
            return Sum::One(
                c,
                Leaf {
                    code: self.named(w, types, rest),
                    pair: None,
                },
            );
        };
        let (ty, value) = (self.universe(level), self.external_type(c));
        let first = self.named(w, ty, value);
        let family = self.named(w, pis(&[(e, var(first))], types.clone()), lams(&[e], rest));
        let (x, y) = (self.v("x"), self.v("_"));
        let both = Rc::new(X::Times(vec![
            (x, var(first)),
            (y, app(&var(family), [var(x)])),
        ]));
        Sum::One(
            c,
            Leaf {
                code: self.named(w, types, both),
                pair: Some((first, family, level, premise)),
            },
        )
    }

    /// The code of `c x̄`; with the hypotheses, also that it stands alone.
    fn coded(
        &mut self,
        w: &Words,
        sum: &Sum,
        c: usize,
        xs: &[V],
        hyps: &[Option<V>],
    ) -> (E, Option<E>) {
        self.el.m.meter.probe();
        let l = self.data.universe;
        let leaf = match sum {
            Sum::One(_, leaf) => *leaf,
            Sum::Two(_, both) => {
                let side = usize::from(c >= both[1].first());
                let (inner, proof) = self.coded(w, &both[side], c, xs, hyps);
                let names = [
                    ["Derive.alone_left", "Derive.decides_left"],
                    ["Derive.alone_right", "Derive.decides_right"],
                ];
                let lemma = self.lemma(w, names[side], &[l]);
                let proof =
                    proof.map(|p| app(&lemma, [both[0].code(), both[1].code(), inner.clone(), p]));
                let con = ConId(self.el.m.data(w.or).first_con.0 + side as u32);
                return (Rc::new(X::Con(con, vec![inner])), proof);
            }
        };
        let [external, rest] = [true, false]
            .map(|it| Vec::from_iter(self.places(c, it).into_iter().map(|k| var(xs[k]))));
        let (external, rest) = (one_or(external, tuple), tuple(rest));
        let of_rest = leaf
            .pair
            .map_or(var(leaf.code), |it| app(&var(it.1), [external.clone()]));
        let proof = (hyps.len() == xs.len())
            .then(|| self.rest_alone(w, c, xs, hyps, of_rest.clone(), rest.clone()));
        let Some((first, family, level, premise)) = leaf.pair else {
            return (rest, proof);
        };
        let lemma = self.lemma(w, ["Derive.alone_pair", "Derive.decides_pair"], &[level, l]);
        let family = if w.sets { var(family) } else { of_rest };
        let proof = proof.map(|p| {
            app(
                &lemma,
                [
                    var(first),
                    family,
                    var(premise),
                    external.clone(),
                    rest.clone(),
                    p,
                ],
            )
        });
        (tuple([external, rest]), proof)
    }

    /// The tuple of the recursive fields stands alone, since each does.
    fn rest_alone(
        &mut self,
        w: &Words,
        c: usize,
        xs: &[V],
        hyps: &[Option<V>],
        ty: E,
        rest: E,
    ) -> E {
        let (env, places, l) = (
            self.env(c, &vars(xs)),
            self.places(c, false),
