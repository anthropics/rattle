// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions that are derived from a data declaration (s6 §6.7), and a record's projection functions.

mod by_fields;
mod confusion;
mod text;

use crate::items::Body;
use crate::{Called, El, Res};
use antt_tree::finding::{Internal, KernelKind, KernelRejected, Matter, Said, Thing};
use antt_tree::ids;
use antt_tree::looks::Prim;
use antt_tree::made::{Declared, Role};
use antt_tree::rows::{Derived, Kernel};
use antt_tree::syntax::{DeclId, DeclKind};
use antt_tree::{Finding, Place};
use antt_values::globals::{Data, Field};
use antt_values::view::catch;
use antt_values::{ConId, DataId, Level, Limit, Name, Node, Stopped, Tm};
use std::rc::Rc;
use text::*;

/// What is known of a constructor's field beside its type.
#[derive(Clone)]
struct Of {
    level: Level,
    /// how many parameters and external fields its type stands under
    under: usize,
    /// a later field's type names it; depends on it
    named: bool,
    depended_on: bool,
}

struct Gen<'e, 'a, 'h> {
    el: &'e mut El<'a, 'h>,
    pad: Pad,
    prim: Prim,
    id: DataId,
    data: &'h Data,
    fields: Vec<Vec<Of>>,
    params: Tele,
    /// the whole names of the sorts, and the names of the constructors
    names: (Vec<String>, Vec<String>),
    /// the declaration's levels; one more; its join with the universe
    own: Vec<Level>,
    kappa: (Level, String),
    top: Level,
    at: Place,
    /// the definition that is being written
    in_hand: Thing,
    /// before that: the constructor and the two fields that are being compared
    asked: Option<(u32, (u32, u32))>,
}

impl Gen<'_, '_, '_> {
    fn v(&mut self, name: &str) -> V {
        // (with the nodes that bind and name it)
        self.el.m.holds_beside(192);
        let name = self.el.m.name(name);
        self.pad.fresh(name)
    }

    fn ps(&self) -> Vec<E> {
        vars(&bound(&self.params))
    }

    fn def(&mut self, id: u32, levels: &[Level]) -> E {
        let (d, levels) = (self.el.m.def_id(id), self.el.m.levels(levels));
        closed(self.el.m.reference(Node::Def(d, levels)))
    }

    /// A derived definition at the parameters.
    fn derived(&mut self, id: u32, kappa: bool) -> E {
        let levels = Vec::from_iter(
            self.own
                .iter()
                .copied()
                .chain(kappa.then_some(self.kappa.0)),
        );
        app(&self.def(id, &levels), self.ps())
    }

    fn begins(&mut self, whole: &str) {
        self.in_hand = Thing::Bare(crate::told::sym(self.el.m.name(whole)));
    }

    fn put(&mut self, whole: &str, kappa: bool, tele: &[(V, E)], ty: E, body: E) -> Res<u32> {
        self.el.m.meter.anew();
        self.el.m.price_terms_anew();
        self.begins(whole);
        let all = [&self.params[..], tele].concat();
        let (ty, body) = (pis(&all, ty), lams(&bound(&all), body));
        let [ty, body] = [ty, body].map(|e| self.el.written_out(&mut self.pad, &e));
        let more = kappa.then_some(&*self.kappa.1);
        let put =
            self.el
                .put_def_with(Role::Derived, whole, more, ty, Body::Defined(body), self.at);
        let definition = self.in_hand;
        put.map(|it| it.0).map_err(|no| match &no.matter {
            Matter::KernelRejected(KernelRejected::RefusedByTheKernel { refused }) => {
                match (refused.kind, refused.sentence) {
                    (KernelKind::LevelTooLarge, sentence) => {
                        KernelRejected::DerivedDefinitionAtTooLargeALevel {
                            definition,
                            sentence,
                        }
                        .at(self.at)
                    }
                    (KernelKind::ResourceLimit, sentence) => {
                        KernelRejected::DerivedDefinitionMetALimit {
                            definition,
                            limit: refused.limit,
                            sentence,
                        }
                        .at(self.at)
                    }
                    (_, sentence) => Internal::DerivedDefinitionRejectedByTheKernel {
                        definition,
                        sentence,
                    }
                    .at(self.at),
                }
            }
            _ => no,
        })
    }

    fn universe(&mut self, l: Level) -> E {
        self.el.universe_text(l)
    }

    fn succ(&mut self, l: Level) -> Level {
        self.el.m.level_succ(l)
    }

    fn unit(&mut self, l: Level) -> E {
        let (r, levels) = (self.el.m.record_id(self.prim.unit), self.el.m.levels(&[l]));
        closed(self.el.m.reference(Node::Record(r, levels)))
    }

    fn sort(&mut self, s: u32, indices: &[E]) -> E {
        let levels = self.el.m.levels(&self.own);
        let former = closed(self.el.m.reference(Node::Data(self.id, s, levels)));
        app(
            &former,
            self.ps().into_iter().chain(indices.iter().cloned()),
        )
    }

    fn con(&self, c: usize, fields: Vec<E>) -> E {
        Rc::new(X::Con(ConId(self.data.first_con.0 + c as u32), fields))
    }

    fn cons_of(&self, s: u32) -> Vec<usize> {
        (0..self.data.cons.len())
            .filter(|&c| self.data.cons[c].sort == s)
            .collect()
    }

    fn field_vars(&mut self, c: usize) -> Vec<V> {
        let all = &self.data.cons[c].names[..self.fields[c].len()];
        all.iter().map(|&x| self.pad.fresh(x)).collect()
    }

    /// What the types of a constructor's fields stand under, where these are the fields.
    fn env(&mut self, c: usize, fields: &[E]) -> Rc<[E]> {
        self.el.m.meter.charge(fields.len() as u64);
        let external = |(f, x): (&Field, &E)| matches!(f, Field::Ext(_)).then(|| x.clone());
        (self.ps().into_iter())
            .chain(
                self.data.cons[c]
                    .fields
                    .iter()
                    .zip(fields)
                    .filter_map(external),
            )
            .collect()
    }

    /// Of a recursive field: its arguments, its sort and its indices.
    fn recursive(&mut self, c: usize, k: usize, env: &Rc<[E]>) -> Option<(Tele, u32, Vec<E>)> {
        let Field::Rec {
            doms,
            sort,
            indices,
            names,
        } = &self.data.cons[c].fields[k]
        else {
            return None;
        };
        let under = self.fields[c][k].under;
        let ys = Vec::from_iter(names.iter().map(|&y| self.pad.fresh(y)));
        let env: Rc<[E]> = env[..under].iter().cloned().chain(vars(&ys)).collect();
        let at = |t, n| Rc::new(X::At(t, env.clone(), under + n));
        let tele = ys
            .iter()
            .zip(doms)
            .enumerate()
            .map(|(n, (&y, &a))| (y, at(a, n)))
            .collect();
        Some((
            tele,
            *sort,
            indices.iter().map(|&e| at(e, doms.len())).collect(),
        ))
    }

    fn field_type(&mut self, c: usize, k: usize, env: &Rc<[E]>) -> E {
        match (&self.data.cons[c].fields[k], self.recursive(c, k, env)) {
            (_, Some((doms, sort, indices))) => pis(&doms, self.sort(sort, &indices)),
            (&Field::Ext(t), _) => Rc::new(X::At(t, env.clone(), self.fields[c][k].under)),
            _ => unreachable!(),
        }
    }

    fn field_tele(&mut self, c: usize, xs: &[V]) -> Tele {
        let env = self.env(c, &vars(xs));
        (0..xs.len())
            .map(|k| (xs[k], self.field_type(c, k, &env)))
            .collect()
    }

    /// The indices of a sort, and an element called `name`.
    fn family(&mut self, s: u32, name: &str) -> Tele {
        let sort = &self.data.sorts[s as usize];
        let is = Vec::from_iter(sort.names.iter().map(|&i| self.pad.fresh(i)));
        let env: Rc<[E]> = self.ps().into_iter().chain(vars(&is)).collect();
        let each = |(k, (&i, &a))| (i, Rc::new(X::At(a, env.clone(), self.params.len() + k)));
        let mut tele = Tele::from_iter(is.iter().zip(&sort.indices).enumerate().map(each));
        tele.push((self.v(name), self.sort(s, &vars(&is))));
        tele
    }

    /// The fields with a hypothesis called `name` after each recursive one: all binders, the fields, the hypotheses by field.
    fn method(&mut self, c: usize, name: &str) -> (Vec<V>, Vec<V>, Vec<Option<V>>) {
        let (xs, mut all, mut hyps) = (self.field_vars(c), Vec::new(), Vec::new());
        for (k, &x) in xs.iter().enumerate() {
            let h = matches!(self.data.cons[c].fields[k], Field::Rec { .. }).then(|| self.v(name));
            all.extend([x].into_iter().chain(h));
            hyps.push(h);
        }
        (all, xs, hyps)
    }

    fn elim(&mut self, s: u32, level: Level, motives: Vec<E>, methods: Vec<E>) -> E {
        let levels = self.el.m.levels(&[&self.own[..], &[level]].concat());
        let head = closed(self.el.m.elim_node(self.id, s, levels));
        app(&head, self.ps().into_iter().chain(motives).chain(methods))
    }

    /// The eliminator of a sort that computes nothing at the other sorts.
    fn elim_alone(
        &mut self,
        s: u32,
        level: Level,
        motive: E,
        mut method: impl FnMut(&mut Self, usize) -> E,
    ) -> E {
        let data = self.data;
        let each = |t| match t == s {
            true => motive.clone(),
            false => lams(&bound(&self.family(t, "_")), self.unit(level)),
        };
        let motives = (0..data.sorts.len() as u32).map(each).collect();
        let each = |c: usize| match self.data.cons[c].sort == s {
            true => method(self, c),
            false => lams(&self.method(c, "_").0, tuple([])),
        };
        let methods = (0..data.cons.len()).map(each).collect();
        self.elim(s, level, motives, methods)
    }

    fn motives(&mut self) -> Tele {
        let data = self.data;
        let each = |s| {
            (
                self.v("P"),
                pis(&self.family(s, "x"), self.universe(self.kappa.0)),
            )
        };
        (0..data.sorts.len() as u32).map(each).collect()
    }

    /// For each recursive field y two parts: `first` at its sort, indices, `y ȳ` and `h ȳ`, and the hypothesis h.
    fn memo(
        &mut self,
        c: usize,
        name: &str,
        types: bool,
        first: impl Fn(u32, Vec<E>, E) -> E,
    ) -> (Vec<V>, Vec<V>, Vec<E>) {
        let (all, xs, hyps) = self.method(c, name);
        let (env, mut parts) = (self.env(c, &vars(&xs)), Vec::new());
        for (k, h) in hyps.into_iter().enumerate() {
            if let (Some(h), Some((doms, sort, mut args))) = (h, self.recursive(c, k, &env)) {
                let ys = bound(&doms);
                let [x, h_at] = [xs[k], h].map(|f| app(&var(f), vars(&ys)));
                args.push(x);
                let first = first(sort, args, h_at.clone());
                parts.extend(if types {
                    [pis(&doms, first), pis(&doms, h_at)]
                } else {
                    [lams(&ys, first), var(h)]
                });
            }
        }
        (all, xs, parts)
    }

    fn below_types(&mut self, ps: &Tele, found: &mut [Derived]) -> Res<Vec<E>> {
        let (sorts, high, top) = (
            self.data.sorts.len() as u32,
            self.succ(self.top),
            self.universe(self.top),
        );
        let (mut methods, mut shared) = (Vec::new(), Vec::new());
        for c in 0..self.data.cons.len() {
            let (all, xs, parts) =
                self.memo(c, "B", true, |s, args, _| app(&var(ps[s as usize].0), args));
            let parts = Tele::from_iter(parts.into_iter().map(|a| (self.v("_"), a)));
            let body = if parts.is_empty() {
                self.unit(self.top)
            } else {
                Rc::new(X::Times(parts))
            };
            methods.push(lams(&all, body));
            if sorts > 1 {
                let (env, mut tele, mut hyps) =
                    (self.env(c, &vars(&xs)), Tele::new(), all.iter().skip(1));
                for (k, x) in self.field_tele(c, &xs).into_iter().enumerate() {
                    tele.push(x);
                    if let Some((doms, ..)) = self.recursive(c, k, &env) {
                        tele.push((*hyps.next().expect("a hypothesis"), pis(&doms, top.clone())));
