


















                    .as_ref()
                    .for_each(|(it, is)| _ = is.then(|| self.peels(it)));
                    .is_some_and(|it| (it.sort, it.doms) == (sort, 0))
                    let fields = (0..info.fields.len()).map(|k| m.out().var(binds - 1 - upto(k)));
                    let fields = Vec::from_iter(fields);
                    m.out().mk(Node::Con(ConId(c), &fields))
                    self.s.laws.literals.get_or_insert(pair);
                && field
                (pair.into_iter().zip(literals))
                .into_iter()
                .map(|it| self.tc.m.quote(self.cx, it)),
                .to_vec()
                // (the constructor's application speaks for the literal from here on)
                // (the one that was met first stands for both)
                _ => m.shift(self.s.graph[elsewhere].term, depth + binds),
                _ if c == own.0 => m.shift(self.s.graph[self.goal.sides[0]].term, depth + binds),
                continue;
                if literals == [true; 2] {
                kept.push(y);
                Law::Injective(k) if c == own.0 => m.out().var(binds - 1 - upto(k as usize)),
                Law::Injective(k) if con.sort == sort && itself(k) => {
                let dependent = self.tc.m.terms.mentions(field, 0, k);
                let literals = pair.map(|it| graph.is_literal(it));
                None => kept.push(y),
                None if !self.s.laws.refused.is_empty() && self.held_against_another(y) => {}
                return false;
                return None;
                s.classes.apart(n).1 = 0;
                s.classes.met.push_back(n);
                self.breaks_off();
                self.breaks_off();
                self.field(pair, k, Law::EqualFields(k), dependent);
                self.field(pair, k, Law::Injective(k), dependent);
                self.not_concluded(from, Not::IllTyped);
                self.s = before;
                self.s.graph.is_literal(y)
                self.s.graph.parts(from[0])[k as usize],
                self.s.laws.given_up = true;
                self.s.laws.proving += self.tc.steps() - began;
                self.s.laws.refused.insert(from);
                self.type_of_part(from[0], k as usize),
                Some(_) => {}
                Some(k) if !self.s.graph.is_literal(y) => kept[k] = kept[k].min(y),
                }
                }
            ),
            .app(by_cases, &[&shared[..], indices, &[body]].concat())
            .classes
            .join(sides[0], sides[1], super::classes::Why::By(e));
            .levels(m.terms.levels_at(former).expect("a data type"));
            .most()
            .saturating_sub(before.laws.proving);
            .terms
            [Shape::Con(c), Shape::Con(d)] => self.constructors(pair, [c, d]),
            [Shape::Rec(_), _] | [_, Shape::Rec(_)] => false,
            [Shape::Rec(a), Shape::Rec(b)] => a == b && self.records(pair),
            _ => (self.goal.ty, self.goal.sides[1]),
            _ => self.written(its, Val::NONE),
            _ => unreachable!("a law's"),
            _ => {
            _ if self.s.laws.refused.contains(&pair) => false,
            By::Law { from, .. } => from,
            fields
            for (k, &dependent) in (0..).zip(&info.dependent) {
            if !declared.is_some_and(|r| self.tc.field_hidden(r, k)) {
            if !self.s.laws.of_records && matches!(self.s.graph[y].shape, Shape::Rec(_)) {
            if s.classes.root(n) == n && s.classes.built(n).len() > 1 {
            if self.shares.left(Bound::StepsOfLaws) == 0 {
            indices.is_empty()
            Law::Injective(k) => (
            let (by, term) = (By::Law { law, from }, Tm(0));
            let binds = it.indices.len() as u32 + 1;
            let binds = upto(info.fields.len());
            let class = self.s.classes.met.pop_front().expect("a class");
            let field = &data.info().cons[(own.0 - data.first_con.0) as usize].recs[k as usize];
            let label = self.tc.m.terms.labels(labels)[k as usize];
            let motive = m.shift(into, depth + binds);
            let serves = (0..kept.len()).filter(|&k| self.held_against(kept[k], y));
            let t = self.tc.mk(Node::Proj(body, label));
            let upto = |k: usize| (k + info.recs[..k].iter().flatten().count()) as u32;
            let value = match law {
            let x = self.s.classes.built(y)[k];
            match serves.min() {
            Node::Data(..) => ty,
            None => {
            return body;
            return false;
            return false;
            return false;
            return self.not_concluded(pair, Not::Dependent(k));
            return self.tc.m.reduced(t);
            return;
            return;
            return;
            self.gives(pair, Law::Apart, self.goal.sides);
            self.not_concluded(pair, Not::PathConstructor);
            self.on_share(Bound::StepsOfLaws, |cc| cc.relates(class));
            self.s.equations.push(Equation { sides, term, by });
            self.shares.met(Bound::StepsOfLaws);
            self.tc.spend(1 + kept.len() as u64);
            shared.push(m.out().lams(binds, motive));
            shared.push(m.out().lams(binds, value));
            Some(None) => {
            Some(Some(from)) => {
            unreachable!("a constructor")
            x < y && self.held_against(x, y)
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
            };
        (0..all).any(|k| {
        );
        *self.s.classes.apart(class) = (kept, held);
        // (if the field is of the type itself, each other constructor goes to itself, so that a chain of uses has one function)
        // (its proof holds those of the uses under it, and the price keeps that from nesting without end)
        // A function by cases into one type: at this constructor the field or the goal's left side, elsewhere the first's field or the right side.
        for ((c, info), con) in (data.first_con.0..).zip(&data.info().cons).zip(&data.cons) {
        for (k, &field) in (0..).zip(fields) {
        for it in &data.sorts {
        for n in s.graph.ids() {
        for y in new {
        if !self.at_one_type(pair[0], pair[1]) {
        if !self.s.laws.peeled.insert(n) {
        if !self.s.laws.uses.contains_key(&(from, law)) && !self.may_conclude(from) {
        if !std::mem::replace(&mut self.s.laws.broken_off, true) {
        if (of, con.sort) != (other.0, other.2.sort) || !one(self) {
        if data.cons.iter().any(|it| it.dims > 0) {
        if dependent {
        if e == next {
        if let (Law::EqualFields(k), Shape::Rec(labels)) = (law, shape) {
        if self.s.classes.same(sides[0], sides[1]) {
        let ((of, data, con, info), other) = (self.tc.m.con_of(c), self.tc.m.con_of(d));
        let (before, began) = ((!all.is_empty()).then(|| self.s.clone())?, self.tc.steps());
        let (c, fields) = self.tc.m.peel(v);
        let (data, (former, args)) = (m.data(d), m.terms.applied(ty));
        let (graph, pair) = (&self.s.graph, [x.min(y), x.max(y)]);
        let (into, elsewhere) = match law {
        let (into, its) = (self.written(into, Val::NONE), self.tc.m.force(its));
        let (mut kept, held) = std::mem::take(self.s.classes.apart(class));
        let (params, indices) = args.split_at(data.params.len());
        let (shape, its) = (self.s.graph[from[0]].shape, self.ty(from[0]));
        let (v, ty) = (self.val(n), self.ty(n));
        let (View::Data(d, sort, ..), Ok(level)) = (m.view(its), level) else {
        let all = self.s.classes.built(y).len();
        let all = Vec::from_iter(proof.laws.iter().map(premise));
        let args = Vec::from_iter(args.iter().map(|&it| m.shift(it, depth)));
        let before = unions(self);
        let by_cases = m.reference(by_cases);
        let by_cases = Node::Elim(d, sort, levels, shared.len() as u32, indices.len() as u32);
        let declared = crate::fields::declared_record(self.tc.m, ty);
        let depth = 1 + under.copied().unwrap_or(0);
        let depth = self.s.laws.depth.get(&n).copied();
        let e = *self.s.laws.uses.entry((from, law)).or_insert(next);
        let fields = Vec::from_iter(
        let held = kept.len();
        let itself = |k: u32| {
        let joined = self.closes_anew();
        let left = Bound::StepsOfLaws
        let level = self.tc.m.sort_of(self.cx.depth, into).level();
        let levels = m
        let levels = m.levels(&[levels, &[level]].concat());
        let m = &mut *self.tc.m;
        let mut new = kept.split_off(held);
        let mut shared = params.to_vec();
        let next = self.s.equations.len() as u32;
        let on = self.s.laws.on && !self.s.laws.given_up;
        let one = |cc: &mut Self| cc.s.graph[pair[0]].tells || cc.at_one_type(pair[0], pair[1]);
        let peeled = self.take(t, Place::At(ty), Met::Normal);
        let premise = |it: &(u32, _)| match self.s.equations[it.0 as usize].by {
        let refused = |cc: &mut Self| all.into_iter().find(|&it| !cc.are_shown_equal(it));
        let s = &mut self.s;
        let serves = match pair.map(|it| graph[it].shape) {
        let Shape::Con(own) = shape else {
        let sides = pair.map(|it| self.s.graph.parts(it)[k as usize]);
        let Some((_, fields, _)) = self.tc.m.record_fields(ty) else {
        let t = self.tc.mk(Node::Con(c, &fields));
        let ty = match self.tc.m.node(self.tc.m.terms.head_of(ty)) {
        let ty = self.tc.m.force(ty);
        let ty = self.ty(pair[0]);
        let under = from.iter().filter_map(|it| self.s.laws.depth.get(it)).max();
        let unions = |cc: &Self| (cc.s.classes.waiting(), cc.s.classes.unions);
        match crate::tc::within(self, |cc| cc.tc, left, refused) {
        new.sort();
        self.computes(n, peeled);
        self.gives(pair, law, sides);
        self.s
        self.s.laws.depth.extend(depth.map(|it| (peeled, it)));
        self.s.laws.depth.extend(sides.map(|it| (it, depth)));
        self.s.laws.not_concluded.push((pair, why));
        self.s.laws.proving += self.tc.steps() - began;
        self.shares.gets_back(Bound::StepsOfLaws);
        self.tc
        self.tc.spend(2 * depth);
        self.tc.spend(all as u64);
        serves && !self.s.laws.refused.contains(&pair)
        Some(joined)
        true
        true
        unions(self) != before
        while on && unions(self) == before && !self.s.classes.met.is_empty() {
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
        } else if c != d {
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
    /// Has the laws look at every class again.
    /// Holds each term that is new to the class against those that stand apart in it: one of each type, but where a proof was refused.
    /// if the steps for such proofs are spent, without any law. Then: whether the sides are still joined.
    /// Joins a literal to its outermost constructor's application.
    /// of a term that a use has for a side, how many uses lie one under another there
    /// pairs from which nothing follows, since the proof that they are equal is refused
    /// the field of this number
    /// the first two different literals that were joined
    /// the literals whose outermost constructor has been written out
    /// The proof is refused. If a use of a law in it has no proof of its own, the classes are made anew without it, and its steps come back;
    /// the steps that went into proofs of their own, and whether these have met the bound
    /// the uses that were found
    /// Uses the laws in the classes where such terms have met, until one has given something. Whether one has.
    /// What the law makes of `body`, which goes from one of `from` to the other along the innermost of `depth` dimensions; `ty` is their type, outside these.
    /// Whether the laws have said all that they say of the second by saying it of the first.
    Apart,
    Dependent(u32),
    depth: Map<Id, u64>,
    EqualFields(u32),
    fn breaks_off(&mut self) {
    fn constructors(&mut self, pair: [Id; 2], [c, d]: [ConId; 2]) -> bool {
    fn field(&mut self, pair: [Id; 2], k: u32, law: Law, dependent: bool) {
    fn gives(&mut self, from: [Id; 2], law: Law, sides: [Id; 2]) {
    fn held_against(&mut self, x: Id, y: Id) -> bool {
    fn held_against_another(&mut self, y: Id) -> bool {
    fn not_concluded(&mut self, pair: [Id; 2], why: Not) {
    fn records(&mut self, pair: [Id; 2]) -> bool {
    fn relates(&mut self, class: Id) {
    given_up: bool,
    IllTyped,
    Injective(u32),
    OpenEntry,
    PathConstructor,
    proving: u64,
    pub broken_off: bool,
    pub fn concluded(&mut self, law: Law, from: [Id; 2], (body, ty): (Tm, Tm), depth: u32) -> Tm {
    pub fn gives_up_a_law(&mut self, proof: &Proof) -> Option<bool> {
    pub fn laws_look_again(&mut self) {
    pub fn peels(&mut self, n: Id) {
    pub fn uses_laws(&mut self) -> bool {
    pub literals: Option<[Id; 2]>,
    pub not_concluded: Vec<([Id; 2], Not)>,
    pub of_records: bool,
    pub on: bool,
    pub peeled: Set<Id>,
    pub refused: Set<[Id; 2]>,
    uses: Map<([Id; 2], Law), u32>,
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Equal record values have equal fields. A use of a law is an equation, whose proof is read when the goal's proof takes it.
//! The laws of constructors: each is injective in the fields whose types name no earlier one, and two are apart.
/// Why nothing was concluded, or not of a field.
impl Cc<'_, '_, '_> {
pub enum Law {
pub enum Not {
pub struct Laws {
use antt_values::{ConId, Map, Node, Set, Tm, Val, View};
use super::graph::{Id, Met, Place, Shape};
use super::proof::Proof;
use super::shares::Bound;
use super::{By, Cc, Equation};
}
}
}
}
