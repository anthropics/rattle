


















                        .chain(cases),
                        .into_iter()
                    &elim,
                    &var(hyps[f].expect("a hypothesis")),
                    .as_ref()
                    .into_iter()
                    .map(|k| self.fields[c][k].level),
                    .map_or(0, |it| it.doms);
                    ["Derive.alone_left", "Derive.decides_left"],
                    ["Derive.alone_right", "Derive.decides_right"],
                    [0, 1].map(|k| proj(&var(a), k))
                    [both[0].code(), both[1].code(), motive]
                    [var(a), var(a)]
                    asked,
                    closed(self.el.m.elim_node(w.or, 0, levels)),
                    code: self.named(w, types, rest),
                    cube(&[k], part(on(var(p), k))),
                    cube(&[k], part(on(var(q), k))),
                    external.clone(),
                    family,
                    functions |= !doms.is_empty();
                    lams(&[p], back),
                    lams(&[paths[n]], proof),
                    lams(&[self.v("_")], y.clone()),
                    p,
                    pair: None,
                    part(var(z)),
                    path,
                    proof.map(|p| app(&lemma, [both[0].code(), both[1].code(), inner.clone(), p]));
                    reached.extend((!reached.contains(sort)).then_some(*sort));
                    rest.clone(),
                    var(first),
                    var(goal),
                    var(premise),
                    vars(&ws).into_iter().chain(args),
                &[(x, y.clone()), (u, app(&alone, [sum.code(), there]))],
                &lemma,
                &then,
                )
                );
                );
                .cons
                .data
                .filter(|c| c.sort == t)
                .flat_map(|c| &c.fields)
                .into_iter()
                .iter()
                .map(|k| (self.v("_"), self.field_type(c, k, &env))),
                [
                [
                ["x", "x", "i"].map(|x| self.v(x)),
                [self.sum(w, left), self.sum(w, right)],
                ],
                ],
                ];
                ];
                app(
                app(&alone, [y.clone(), var(x)]),
                app(&var(hyps[f].expect("a hypothesis")), [there]),
                c,
                code: self.named(w, types, both),
                cube(&[i], proj(&on(var(p), i), n)),
                cube(&[i], tuple(paths.iter().map(|&p| on(var(p), i)))),
                e.clone()
                if let Field::Rec { doms, sort, .. } = f {
                lams(&[a], self.con(*c, self.taken_apart(*c, &e, &r)))
                lams(&all, g.coded(&w, &sum, c, &xs, &[None; 0]).0)
                lams(&all, Rc::new(X::Cube(vec![i], g.con(c, vars(&xs)))))
                lams(&ws, on(on(square, i), j))
                Leaf {
                let (all, xs, _) = g.method(c, "_");
                let (all, xs, _) = g.method(c, "_");
                let (elim, motive) = (
                let (inner, proof) = self.coded(w, &both[side], c, xs, hyps);
                let (x, of) = (self.v("s"), self.lemma(&w, ["IsSet", "Discrete"], &[level]));
                let [e, r] = if leaf.pair.is_some() {
                let args = [
                let cases = [self.decoded(w, &both[0], y), self.decoded(w, &both[1], y)];
                let con = ConId(self.el.m.data(w.or).first_con.0 + side as u32);
                let doms = self.data.info().cons[c].recs[f]
                let lemma = self.lemma(w, names[side], &[l]);
                let levels = self.el.m.levels(&[l, l]);
                let names = [
                let part = |r: E| app(&proj(&r, n), vars(&ws));
                let proof =
                let side = usize::from(c >= both[1].first());
                let square = app(
                let ws = Vec::from_iter((0..doms).map(|_| self.v("w")));
                pair: Some((first, family, level, premise)),
                proj(&var(z), n),
                proj([e, r][k], next[k] - 1)
                return (Rc::new(X::Con(con, vec![inner])), proof);
                return lams(&all, tuple([]));
                self.cons_of(t),
                self.el.m.levels(&[l]),
                self.field_type(c, f, &env),
                self.lemma(w, ["", "Derive.and_then"], &[l, l]),
                self.places(c, true)
                self.sort(t, &[]),
                tele.push((self.v("_"), app(&of, [self.external_type(c)])));
                there.clone(),
                var(goal),
                var(xs[f]),
                w.given.push((c, x, level));
                }
                } else {
                },
                };
            "{}.{}_by_fields",
            &decided,
            (["x"; 4].map(|x| self.v(x)), ["i"; 3].map(|x| self.v(x)));
            (false, x) => lams(&[x], self.unit(l)),
            (true, x) => lams(&[x], app(&alone, [self.sort(t, &[]), var(x)])),
            (x, var(first)),
            (y, app(&var(family), [var(x)])),
            )
            ));
            );
            );
            );
            );
            );
            );
            );
            );
            .and(self.el.looks.built_in("Prim.Derive.other_way"))
            .built_in("Prim.Derive.×_discrete")
            .collect()
            .el
            .el
            .filter(|&&t| self.data.cons.iter().any(|c| c.sort == t))
            .iter()
            .looks
            .m
            .map(|it| it.0)
            .map(|it| Vec::from_iter(self.places(c, it).into_iter().map(|k| var(xs[k]))));
            .map_or(var(leaf.code), |it| app(&var(it.1), [external.clone()]));
            .node(self.el.m.terms.head_of(self.el.beneath(ty, 3).1))
            .pair
            .then(|| self.rest_alone(w, c, xs, hyps, of_rest.clone(), rest.clone()));
            [
            ],
            app(
            c,
            coded.push((t, sum, retract));
            else {
            for f in self
            found.discrete = Some(self.by(s, &reached, words(false))?);
            given: Vec::new(),
            if k == 0 && external == 1 {
            if let Some(level) = levels.into_iter().reduce(|a, b| self.el.m.level_max(a, b)) {
            if w.sets { "set" } else { "discrete" }
            lams(&all, app(&var(*retract), [self.con(c, vars(&xs)), proof]))
            Leaf {
            let (all, xs, hyps) = self.method(c, "h");
            let (asked, back) = (
            let (both, levels) = (
            let (cons, y, [x, u, i]) = (
            let (left, right) = cons.split_at(cons.len() / 2);
            let (then, there) = (
            let back = self.elim_alone(t, l, lams(&[x], round), |g, c| {
            let code = self.named(w, types, app(&or, both.iter().map(Sum::code)));
            let each = |(n, &f): (usize, &usize)| {
            let from = self.decoded(&w, &sum, &y);
            let from = var(self.named(&mut w, pis(&[(u, sum.code())], y.clone()), from));
            let k = usize::from(matches!(f, Field::Rec { .. }));
            let lemma = self.lemma(&w, ["Derive.alone_retract", "Derive.decides_retract"], &[l]);
            let levels = Vec::from_iter(
            let or = closed(self.el.m.reference(Node::Data(w.or, 0, levels)));
            let parts = Vec::from_iter(places.iter().enumerate().map(each));
            let path = Rc::new(X::Path(
            let proof = self.coded(&w, sum, c, &xs, &hyps).1.expect("a proof");
            let retract = self.named(&mut w, ty, app(&lemma, [y, sum.code(), to, from, back]));
            let round = Rc::new(X::Path(y.clone(), app(&from, [there.clone()]), var(x)));
            let Some((_, sum, retract)) = coded.iter().find(|it| it.0 == self.data.cons[c].sort)
            let sum = self.sum(&mut w, &cons);
            let there = app(&to, [var(x)]);
            let to = self.elim_alone(t, l, lams(&[u], sum.code()), |g, c| {
            let to = var(self.named(&mut w, pis(&[(u, y.clone())], sum.code()), to));
            let ty = pis(
            lets: Vec::new(),
            next += 1;
            next[k] += 1;
            or,
            pis(&tele, app(&of, [self.sort(s, &[])])),
            proof = app(
            Rc::new(X::Times(rest))
            Rc::new(X::Times(tele))
            return (rest, proof);
            return lams(&[z, p, q], cube(&[i], cube(&[j], tuple(parts))));
            return Ok(());
            return Sum::One(
            return Sum::Two(code, Box::new(both));
            self.data.universe,
            self.elim(s, l, motives, methods),
            self.env(c, &vars(xs)),
            self.lemma(&w, ["IsSet", "Discrete"], &[l]),
            self.names.0[s as usize],
            self.places(c, false)
            self.places(c, false),
            self.unit(l)
            sets,
            Sum::One(_, Leaf { code, .. }) | Sum::Two(code, _) => var(*code),
            Sum::One(_, leaf) => *leaf,
            Sum::One(c, leaf) => {
            Sum::One(it, _) => *it,
            Sum::Two(_, both) => both[0].first(),
            Sum::Two(_, both) => {
            Sum::Two(_, both) => {
            tele.remove(0).1
            unreachable!("a sum")
            Vec::from_iter(w.given.iter().map(|it| it.1)),
            {
            |is: &[V], e| Rc::new(X::Cube(is.to_vec(), e)),
            |p: E, i| Rc::new(X::On(p, vec![var(i)])),
            }
            }
            }
            }
            }
            }
            } else {
            });
            });
            },
            };
            };
        &mut self,
        &mut self,
        (tuple([external, rest]), proof)
        )
        );
        );
        );
        );
        );
        );
        );
        ]));
        all.filter(|it| matches!(it.1, Field::Ext(_)) == external)
        all.remove(0)
        c: usize,
        c: usize,
        else {
        else {
        for &t in reached
        for (n, &f) in places.iter().enumerate().rev() {
        for c in (0..self.data.cons.len()).filter(|&c| reached.contains(&self.data.cons[c].sort)) {
        found.is_set = Some(self.by(s, &reached, words(true))?);
        hyps: &[Option<V>],
        hyps: &[Option<V>],
        if !functions {
        if tele.len() == 1 {
        if w.sets {
        lams(&[z], lets(&[shared], proof))
        let &[c] = cons else {
        let ([z, p, q, goal], [i, j, k]) =
        let (body, of) = (
        let (env, places, l) = (
        let (external, mut next) = (self.places(c, true).len(), [0, 0]);
        let (external, rest) = (one_or(external, tuple), tuple(rest));
        let (l, a) = (self.data.universe, self.v("a"));
        let (l, mut tele, mut coded) = (self.data.universe, Tele::new(), Vec::new());
        let (l, types) = (self.data.universe, self.universe(self.data.universe));
        let (mut reached, mut next, mut functions) = (vec![s], 0, false);
        let (on, cube) = (
        let (ty, given) = (
        let (ty, value) = (self.universe(level), self.external_type(c));
        let (x, y) = (self.v("x"), self.v("_"));
        let [external, rest] = [true, false]
        let all = self.data.cons[c].fields.iter().enumerate();
        let all = self.field_tele(c, &xs);
        let alone = self.lemma(&w, ["Derive.Alone", "Derive.Decides"], &[l]);
        let both = Rc::new(X::Times(vec![
        let data = self.data;
        let decided = self.lemma(w, ["", "Derive.decided"], &[l]);
        let e = self.v("e");
        let each = |f: &Field| {
        let env = self.env(c, &self.taken_apart(c, &var(e), &var(e)));
        let family = if w.sets { var(family) } else { of_rest };
        let family = self.named(w, pis(&[(e, var(first))], types.clone()), lams(&[e], rest));
        let first = self.named(w, ty, value);
        let flip = self.el.m.def_id(flip);
        let l = self.data.universe;
        let leaf = match sum {
        let lemma = self.lemma(w, ["Derive.alone_pair", "Derive.decides_pair"], &[level, l]);
        let method = |c: usize| {
        let methods = (0..data.cons.len()).map(method).collect();
        let motive = |t| match (reached.contains(&t), self.v("x")) {
        let motives = (0..data.sorts.len() as u32).map(motive).collect();
        let mut proof = app(
        let mut tele = Tele::from_iter(self.places(c, true).into_iter().map(|k| all[k].clone()));
        let name = format!("Prim.{}", if w.sets { set } else { discrete });
        let Node::Data(or, ..) = self
        let of_rest = leaf
        let paths = Vec::from_iter(places.iter().map(|_| self.v("x")));
        let proof = (hyps.len() == xs.len())
        let proof = proof.map(|p| {
        let rest = if rest.is_empty() {
        let rest = Tele::from_iter(
        let shared = (goal, self.universe(l), Rc::new(X::Path(ty, rest, var(z))));
        let Some(&(_, premise, level)) = w.given.iter().find(|it| it.0 == c) else {
        let Some((first, family, level, premise)) = leaf.pair else {
        let Some(flip) = self
        let ty = self.el.m.type_text(flip);
        let whole = format!(
        let words = |sets| Words {
        let x = self.v("x");
        let xs = self.field_vars(c);
        many(all)
        match self {
        match self {
        match sum {
        Ok(())
        reached.sort_unstable();
        rest: E,
        self.data.cons[c].fields.iter().map(each).collect()
        self.def(self.el.looks.built_in(&name).expect("a lemma"), levels)
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.put(&whole, false, &[], ty, lams(&given, lets(&w.lets, body)))
        sum: &Sum,
        Sum::One(
        ty: E,
        w.lets.push((x, ty, value));
        w: &Words,
        w: &Words,
        while let Some(&t) = reached.get(next) {
        x
        xs: &[V],
        xs: &[V],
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
        } else {
        } else {
        });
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
    ) -> (E, Option<E>) {
    ) -> E {
    /// The code of `c x̄`; with the hypotheses, also that it stands alone.
    /// The fields, where the external ones are parts of `e` and the others of `r`.
    /// The first of its constructors, which stand in order.
    /// the premises, by constructor
    /// The tuple of the recursive fields stands alone, since each does.
    code: V,
    fn by(&mut self, s: u32, reached: &[u32], mut w: Words) -> Res<u32> {
    fn code(&self) -> E {
    fn coded(
    fn decoded(&mut self, w: &Words, sum: &Sum, y: &E) -> E {
    fn external_type(&mut self, c: usize) -> E {
    fn first(&self) -> usize {
    fn lemma(&mut self, w: &Words, [set, discrete]: [&str; 2], levels: &[Level]) -> E {
    fn named(&mut self, w: &mut Words, ty: E, value: E) -> V {
    fn places(&self, c: usize, external: bool) -> Vec<usize> {
    fn rest_alone(
    fn sum(&mut self, w: &mut Words, cons: &[usize]) -> Sum {
    fn taken_apart(&self, c: usize, e: &E, r: &E) -> Vec<E> {
    given: Vec<(usize, V, Level)>,
    if all.len() == 1 {
    lets: Vec<(V, E, E)>,
    One(usize, Leaf),
    or: DataId,
    pair: Option<(V, V, Level, V)>,
    pub(super) fn by_fields(&mut self, s: u32, found: &mut Derived) -> Res {
    sets: bool,
    Two(V, Box<[Sum; 2]>),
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
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A plain data type is a set, and has decidable equality, if its fields do.
/// The code of a constructor: its type, and that of its external fields with the family of the others over it.
/// The codes of some constructors, as a balanced sum.
enum Sum {
fn one_or(mut all: Vec<E>, many: impl FnOnce(Vec<E>) -> E) -> E {
impl Gen<'_, '_, '_> {
impl Sum {
struct Leaf {
struct Words {
use antt_tree::rows::Derived;
use antt_values::globals::Field;
use antt_values::{ConId, DataId, Level, Node};
use crate::Res;
use std::rc::Rc;
use super::Gen;
use super::text::*;
}
}
}
}
}
}
