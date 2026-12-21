// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What needs records or a look by conversion. It comes late, since it can change the way of a proof that the earlier means find.

use super::Cc;
use super::graph::{Id, Met, Place, Shape};
use super::means::Came;
use super::shares::{Bound, SMALL};
use crate::Tc;
use antt_tree::call::Follows;
use antt_values::globals::Extension;
use antt_values::{Binder, ConId, DIM, Kind, Map, Name, Node, Set, Tm, Val};

/// How many compositions and partial elements are held against each other.
const FORMS_OF_THE_CUBE: usize = 12;
/// The steps after which no further round of looks is begun.
const FOR_THE_ROUNDS: u64 = 250_000;
/// The steps for the calls of λs.
const FOR_LAMBDAS: u64 = 250_000;
/// The steps for one pair of applications with cubical arguments, and those after which no pair is begun.
const FOR_A_PAIR: [u64; 2] = [50_000, 100_000];
/// The steps in which to see that a type has one element.
const AT_A_GLANCE: u64 = 1_000;

#[derive(Clone, Default)]
pub struct Late {
    /// it has run
    pub has_run: bool,
    /// how many terms have had a look at their types
    typed: usize,
    /// how many have been looked through for constructors of numbers, characters and texts, and those of these that equal no literal yet
    sorted: usize,
    to_fold: Vec<(Id, ConId, Extension)>,
    /// pairs that were compared, and λs with the arguments at which they were called
    compared: Set<[Id; 2]>,
    called: Set<[Id; 2]>,
    /// the terms and unions that there were when the calls of λs last came to nothing
    in_vain: Option<(usize, u32)>,
}

impl Cc<'_, '_, '_> {
    /// A look that may be broken off, which is not told.
    fn look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Tc) -> T) -> Option<T> {
        let marks = self.tc.marks();
        let seen = self.tc.a_later_step(steps, work);
        self.tc.put_back(marks);
        seen
    }

    /// Joins the two if they convert within these steps. Each pair is asked once.
    fn joins_if_they_convert(&mut self, [a, b]: [Id; 2], steps: u64) -> bool {
        if self.s.classes.same(a, b) || !self.s.late.compared.insert([a, b]) {
            return false;
        }
        let one = self.convert([a, b], steps);
        if one {
            self.computes(a, b);
        }
        one
    }

    /// Whether the two are seen to convert within these steps.
    pub fn convert(&mut self, both: [Id; 2], steps: u64) -> bool {
        let ([s, t], [u, v]) = (both.map(|it| self.ty(it)), both.map(|it| self.val(it)));
        let depth = self.cx.depth as usize;
        let convert = |tc: &mut Tc| tc.m.conv_ty(depth, s, t) && tc.m.conv(depth, s, u, v);
        s != Val::DEAD && t != Val::DEAD && self.look(steps, convert) == Some(true)
    }

    /// The looks, with cheap computing after each gain. Whether the sides are joined.
    pub fn late(&mut self) -> bool {
        let told = (self.shares.clone(), self.s.laws.broken_off);
        self.shares.gets_back(Bound::StepsOfLaws);
        self.s.late.has_run = true;
        if !std::mem::replace(&mut self.s.laws.of_records, true) {
            self.laws_look_again();
        }
        let looks: [fn(&mut Self); 6] = [
            Self::writes_records_out,
            Self::folds_literals,
            Self::reads_all_fields,
            Self::joins_only_elements,
            |cc| _ = cc.joins_if_they_convert(cc.goal.sides, SMALL),
            Self::compares_forms_of_the_cube,
        ];
        let (mut unions, began) = (self.s.classes.unions, self.tc.steps());
        while !(self.close() || looks.iter().any(|look| (look(self), self.close()).1)) {
            if unions == self.s.classes.unions || self.tc.steps() - began > FOR_THE_ROUNDS {
                break;
            }
            self.shares.anew(true);
            self.shares.ran_out = false;
            if self.computes_all() {
                break;
            }
            unions = self.s.classes.unions;
        }
        (self.shares, self.s.laws.broken_off) = told;
        self.joined()
    }

    /// The same, with its proof. If that is ill typed nothing is left behind, so that other means may find another.
    pub fn tries_late(&mut self) -> Result<(), Came> {
        let before = self.s.clone();
        match self.tries(Self::late) {
            Err(Came::Apart) => self.s = before,
            came => came?,
        }
        self.s.late.has_run = true;
        Ok(())
    }

    /// A term of a record type whose class has each of its projections in sight is the record of these.
    fn writes_records_out(&mut self) {
        let (mut subjects, mut labels) = (Vec::new(), Map::<Id, Vec<Name>>::default());
        let s = &self.s;
        for n in s.graph.ids() {
            let Shape::Proj(label) = s.graph[n].shape else {
                continue;
            };
            let (of, record) = (s.graph.parts(n)[0], |it: &Id| {
                matches!(s.graph[*it].shape, Shape::Rec(_))
            });
            if !s.classes.built(of).iter().any(record) {
                let all = labels.entry(s.classes.root(of)).or_default();
                subjects.extend(all.is_empty().then_some(of));
                all.push(label);
            }
        }
        for of in subjects {
            let ty = self.ty(of);
            let ty = if ty == Val::DEAD {
                ty
            } else {
                self.tc.m.force(ty)
            };
            let Some((_, _, own)) = self.tc.m.record_fields(ty) else {
                continue;
            };
            let (all, seen) = (
                self.tc.m.terms.labels(own),
                &labels[&self.s.classes.root(of)],
            );
            let declared = crate::fields::declared_record(self.tc.m, ty);
            let private = declared.and_then(|r| crate::fields::private_field(self.tc, r));
            let v = self.val(of);
            let shows = |k: usize| {
                seen.contains(&all[k]) || {
                    let field = self.tc.m.field_type(ty, v, k);
                    self.only_element(field).is_some()
                }
            };
            if private.is_none() && (0..all.len()).all(shows) {
                let subject = self.s.graph[of].term;
                let fields =
                    Vec::from_iter(all.iter().map(|&l| self.tc.mk(Node::Proj(subject, l))));
                let t = self.tc.mk(Node::Rec(own, &fields));
                self.take(t, Place::At(ty), Met::Written);
            }
        }
    }

    /// A constructor of numbers, characters or texts over what equals literals is a literal.
    #[expect(
        clippy::disallowed_methods,
        reason = "bindings are in the key of the session"
    )]
    pub fn folds_literals(&mut self) {
        let bound = [Extension::Nat, Extension::Char, Extension::String];
        let bound = bound.map(|x| (x, self.tc.m.literal_sort(x)));
        let (s, m) = (&mut self.s, &*self.tc.m);
        let from = std::mem::replace(&mut s.late.sorted, s.graph.order.len());
        let of_a_bound_sort = |&n: &Id| match s.graph[n].shape {
            Shape::Con(c) => {
                (bound.iter().find(|it| it.1 == Some(m.con_ref(c).data))).map(|it| (n, c, it.0))
            }
            _ => None,
        };
        (s.late.to_fold).extend(s.graph.order[from..].iter().filter_map(of_a_bound_sort));
        // (parts come first, so a tower folds in one pass)
        let (mut all, mut known) = (std::mem::take(&mut s.late.to_fold), Map::default());
        self.tc.spend(all.len() as u64 / 8);
        all.retain(|&(n, c, x)| {
            let s = &self.s;
            let mut literal = |n: Id| {
                let mut all = s.classes.built(n).iter().copied();
                *(known.entry(s.classes.root(n)))
                    .or_insert_with(|| all.find(|&it| s.graph.is_literal(it)))
            };
            if literal(n).is_some() {
                return false;
            }
            let parts = s.graph.parts(n).iter().map(|&it| literal(it));
            let whole = parts.collect::<Option<Vec<_>>>().and_then(|parts| {
                self.on_share(Bound::ConstructorsPutIn, |cc| cc.folded(n, (c, x), &parts))?
            });
            known.insert(self.s.classes.root(n), whole);
            whole.is_none()
        });
        self.s.late.to_fold = all;
    }

    /// The literal that the constructor makes of these, if they are of the types that its application `n` asks for.
    fn folded(&mut self, n: Id, (c, x): (ConId, Extension), parts: &[Id]) -> Option<Id> {
        for (k, &it) in parts.iter().enumerate() {
            let (asked, has) = (self.type_of_part(n, k), self.ty(it));
            (self.tc.m.conv_ty(self.cx.depth as usize, asked, has)).then_some(())?;
        }
        let values = Vec::from_iter(parts.iter().map(|&it| self.val(it)));
        let (v, ty) = (self.tc.m.con_value(c, &values), self.ty(n));
        let v = self.tc.m.literal(x, v)?;
        let whole = self.read(v, ty);
