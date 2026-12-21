// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Congruences of constructors, their helpers, and no confusion.

use super::text::*;
use super::{Gen, Of};
use crate::Res;
use antt_tree::rows::Derived;
use antt_values::{Level, Node};
use std::rc::Rc;

/// The two sides of a constructor's fields, and the equations between them. An entry that nothing names may be anything.
#[derive(Clone)]
struct Sides {
    c: usize,
    s: Rc<[E]>,
    /// what the types of the first side's fields stand under
    env: Rc<[E]>,
    t: Vec<E>,
    e: Vec<E>,
}

impl Gen<'_, '_, '_> {
    fn id(&mut self, l: Level, a: E, x: E, y: E) -> E {
        let (d, levels) = (self.el.m.data_id(self.prim.id.data), self.el.m.levels(&[l]));
        app(
            &closed(self.el.m.reference(Node::Data(d, 0, levels))),
            [a, x, y],
        )
    }

    fn refl(&mut self) -> E {
        Rc::new(X::Con(
            self.el.m.con_id(self.prim.refl.data, self.prim.refl.con),
            Vec::new(),
        ))
    }

    /// What the helper at the dependent place d takes: places among the sides' fields and equations.
    fn taken_by(&self, c: usize, d: usize) -> [Vec<usize>; 3] {
        let all = &self.fields[c];
        let first = all
            .iter()
            .position(|f| f.depended_on)
            .expect("a dependent place");
        let upto = |wanted: fn(&Of) -> bool| (0..=d).filter(|&k| wanted(&all[k])).collect();
        [
            upto(|f| f.named),
            (first..all.len()).collect(),
            upto(|f| f.depended_on),
        ]
    }

    /// The fields after d as one type, where `at` stands for field d; one field alone is its type.
    fn tail_type(&mut self, it: &Sides, d: usize, at: E) -> (E, Level) {
        let xs = Vec::from_iter((d + 1..it.s.len()).map(|_| self.v("x")));
        let fields = Vec::from_iter(it.s[..d].iter().cloned().chain([at]).chain(vars(&xs)));
        let env = self.env(it.c, &fields);
        let mut tele = Tele::from_iter(
            (d + 1..)
                .zip(xs)
                .map(|(k, x)| (x, self.field_type(it.c, k, &env))),
        );
        let levels = Vec::from_iter(self.fields[it.c][d + 1..].iter().map(|f| f.level));
        let level = levels
            .into_iter()
            .reduce(|a, b| self.el.m.level_max(a, b))
            .expect("a field");
        (
            if tele.len() == 1 {
                tele.remove(0).1
            } else {
                Rc::new(X::Times(tele))
            },
            level,
        )
    }

    /// The fields after d, moved along the equation at d.
    fn moved(&mut self, it: &Sides, d: usize, tails: &[(u32, u32)]) -> E {
        let (y, env) = (self.v("y"), it.env.clone());
        let (line, level) = self.tail_type(it, d, var(y));
        let mut parts =
            Vec::from_iter((d + 1..it.s.len()).map(|k| self.component(it, k, d, tails)));
        let parts = if parts.len() == 1 {
            parts.remove(0)
        } else {
            tuple(parts)
        };
        let (tr, ty) = (
            self.def(self.prim.tr, &[self.fields[it.c][d].level, level]),
            self.field_type(it.c, d, &env),
        );
        let from = self.component(it, d, d, tails);
        app(
            &tr,
            [
                ty,
                it.s[d].clone(),
                lams(&[y], line),
                from,
                it.e[d].clone(),
                parts,
            ],
        )
    }

    /// Field k of the second side, after the equations before `upto` have moved it.
    fn component(&mut self, it: &Sides, k: usize, upto: usize, tails: &[(u32, u32)]) -> E {
        self.el.m.meter.probe();
        let Some(d) = self.fields[it.c][..upto]
            .iter()
            .rposition(|f| f.depended_on)
        else {
            return it.t[k].clone();
        };
        let Some(&(_, tail)) = tails.iter().find(|it| it.0 == d as u32) else {
            return self.moved(it, d, tails);
        };
        let [s, t, e] = self.taken_by(it.c, d);
        let pick = |from: &[E], which: Vec<usize>| {
            Vec::from_iter(which.into_iter().map(|k| from[k].clone()))
        };
        let args = [pick(&it.s, s), pick(&it.t, t), pick(&it.e, e)].concat();
        proj(&app(&self.derived(tail, false), args), k - d - 1)
    }

    fn equation(&mut self, it: &Sides, k: usize, env: &Rc<[E]>, tails: &[(u32, u32)]) -> E {
        let (ty, there) = (
            self.field_type(it.c, k, env),
            self.component(it, k, k, tails),
        );
        self.id(self.fields[it.c][k].level, ty, it.s[k].clone(), there)
    }

    /// New variables for the second side and the equations from place `from` on, with their types.
    fn generalized(&mut self, it: &mut Sides, from: usize, tails: &[(u32, u32)]) -> (Tele, Tele) {
        self.generalized_to(it, from, it.s.len(), tails)
    }

    /// `generalized`, with the equations before `upto` alone.
    fn generalized_to(
        &mut self,
        it: &mut Sides,
        from: usize,
        upto: usize,
        tails: &[(u32, u32)],
    ) -> (Tele, Tele) {
        if from == it.s.len() {
            return Default::default();
        }
        let (ts, es) = (
            self.field_vars(it.c),
            Vec::from_iter(it.s.iter().map(|_| self.v("e"))),
        );
        for k in from..ts.len() {
            (it.t[k], it.e[k]) = (var(ts[k]), var(es[k]));
        }
        let (s_env, t_env) = (it.env.clone(), self.env(it.c, &it.t));
        let fields = (from..ts.len())
            .map(|k| (ts[k], self.field_type(it.c, k, &t_env)))
            .collect();
        (
            fields,
            (from..upto)
                .map(|k| (es[k], self.equation(it, k, &s_env, tails)))
                .collect(),
        )
    }

    fn sides_at(&mut self, c: usize, xs: &[V]) -> Sides {
        let s = vars(xs);
        Sides {
            c,
            env: self.env(c, &s),
            t: s.clone(),
            e: s.clone(),
            s: s.into(),
        }
    }

    fn sides(&mut self, c: usize) -> (Tele, Sides) {
        let xs = self.field_vars(c);
        (self.field_tele(c, &xs), self.sides_at(c, &xs))
    }

    /// The goal `Id Y lhs (c t̄)` from the equations at j and after it.
    fn congruence(&mut self, it: &Sides, j: usize, goal: &[E; 2], tails: &[(u32, u32)]) -> E {
        if j == it.s.len() {
            return self.refl();
        }
        self.el.m.deeper();
        self.el.m.meter.charge(5 * it.s.len() as u64);
        self.el.m.will_hold_beside(3 * size_of_val(&it.t[..]));
        let (b, p, universe, env) = (self.v("b"), self.v("p"), self.data.universe, it.env.clone());
        let (mut moving, depended_on) = (it.clone(), self.fields[it.c][j].depended_on);
        (moving.t[j], moving.e[j]) = (var(b), var(p));
        let from = if depended_on { j + 1 } else { it.s.len() };
        let (fields, equations) = self.generalized(&mut moving, from, tails);
        let there = self.con(it.c, std::mem::take(&mut moving.t));
        drop(moving);
        let mut done = it.clone();
        (done.t[j], done.e[j]) = (it.s[j].clone(), self.refl());
        let motive = pis(
            &[fields, equations].concat(),
            self.id(universe, goal[0].clone(), goal[1].clone(), there),
        );
        let (fields, equations) = self.generalized(&mut done, from, tails);
        let base = lams(
            &bound(&[fields, equations].concat()),
            self.congruence(&done, j + 1, goal, tails),
        );
        let (j_rule, ty) = (
            self.def(self.prim.j, &[self.fields[it.c][j].level, universe]),
            self.field_type(it.c, j, &env),
        );
        let front = [
            ty,
            it.s[j].clone(),
            lams(&[b, p], motive),
            base,
            it.t[j].clone(),
            it.e[j].clone(),
        ];
        app(
            &j_rule,
            front
                .into_iter()
