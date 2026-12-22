




















                        .filter(|&&it| !s.classes.same(it, n))
                        .map(|&it| [it, n]),
                    .or_insert_with(|| all.find(|&it| s.graph.is_literal(it)))
                    applied.insert(s.graph.parts(n)[0]);
                    break;
                    cubical.insert(s.classes.root(n));
                    first
                    let field = self.tc.m.field_type(ty, v, k);
                    return true;
                    return true;
                    self.only_element(field).is_some()
                    Vec::from_iter(all.iter().map(|&l| self.tc.mk(Node::Proj(subject, l))));
                && s.graph[n].shape == Shape::Whole
                &labels[&self.s.classes.root(of)],
                (bound.iter().find(|it| it.1 == Some(m.con_ref(c).data))).map(|it| (n, c, it.0))
                );
                *(known.entry(s.classes.root(n)))
                .filter(|it| !s.late.called.contains(it))
                all.push(label);
                break;
                break;
                break;
                cc.shares.anew(true);
                cc.shares.ran_out = false;
                continue;
                continue;
                continue;
                continue;
                continue;
                gained |= cc.joins_if_they_convert(pair, FOR_A_PAIR[0]);
                HCom(..) | Coe(_) | FCoe(_) | TCoe(..) | Sys(_) | Lam(Binder::Proof(_), _)
                if cc.close() {
                if cc.close() || cc.computes_all() || cc.late() {
                if cc.tc.steps() - from > FOR_A_PAIR[1] {
                if s.graph[n].shape == Shape::App {
                if terms.flags(s.graph[n].term) & DIM != 0 {
                it,
                lambdas.entry(s.classes.root(n)).or_default().push(n);
                let all = labels.entry(s.classes.root(of)).or_default();
                let fields =
                let first = those.iter().take(FORMS_OF_THE_CUBE);
                let it = self.take(t, Place::At(ty), Met::Normal);
                let mut all = s.classes.built(n).iter().copied();
                let subject = self.s.graph[of].term;
                let t = self.tc.mk(Node::Rec(own, &fields));
                matches!(s.graph[*it].shape, Shape::Rec(_))
                near.extend((s.graph[n].shape == Shape::App || s.graph.is_built(n)).then_some(n));
                pairs.extend(
                return false;
                seen.contains(&all[k]) || {
                self.computes(n, it);
                self.joins_if_they_convert([a, b], SMALL);
                self.on_share(Bound::ConstructorsPutIn, |cc| cc.folded(n, (c, x), &parts))?
                self.reads_the_field(n, false);
                self.take(t, Place::At(ty), Met::Written);
                self.tc.m.force(ty)
                self.tc.m.terms.labels(own),
                shape => (Err(shape.words(s.graph[n].term)), s.graph.parts(n)),
                Shape::App => (Ok((head, spine.len())), &[][..]),
                subjects.extend(all.is_empty().then_some(of));
                todo.extend(s.graph.parts(n));
                ty
                unreachable!("an application")
                |it: &Id| (s.graph[*it].shape == Shape::App).then(|| s.graph.parts(*it)[0]);
                || matches!(self.tc.m.node(it.term), Node::Var(_) | Node::Def(..));
                }
                }
                }
                }
                }
                }
            (self.tc.m.conv_ty(self.cx.depth as usize, asked, has)).then_some(())?;
            )
            );
            .filter(|&&n| s.graph[n].shape == Shape::App);
            .graph
            .iter()
            .order
            // (a constructor's application or a record value counts as a call at its fields)
            _ => None,
            all.map(move |&it| [it, x])
            came => came?,
            cc.computes_all() || cc.late()
            cc.shares.anew(false);
            Err(Came::Apart) => self.s = before,
            for &a in &all[..k] {
            for n in s.classes.members(class).filter(|_| new) {
            for pair in cc.calls_with_cubical_arguments() {
            for those in &others[usize::from(!own)..] {
            gained && cc.late()
            if !(it.whole && neutral) {
            if !s.classes.built(of).iter().any(record) {
            if let Node::Lam(Binder::Term, _) = self.tc.m.node(s.graph[n].term)
            if let Shape::Proj(_) = self.s.graph[n].shape {
            if let Some(t) = element {
            if literal(n).is_some() {
            if private.is_none() && (0..all.len()).all(shows) {
            if self.close() {
            if self.computes_all() {
            if unions == self.s.classes.unions || self.tc.steps() - began > FOR_THE_ROUNDS {
            known.insert(self.s.classes.root(n), whole);
            let &[f, x] = s.graph.parts(n) else {
            let (&head, spine) = spine.split_last().expect("a head");
            let (all, seen) = (
            let (asked, has) = (self.type_of_part(n, k), self.ty(it));
            let (from, mut gained) = (cc.tc.steps(), false);
            let (of, fields) = match s.graph[n].shape {
            let (of, record) = (s.graph.parts(n)[0], |it: &Id| {
            let [function, argument] = [f, x].map(|it| self.val(it));
            let [of, function, argument] = [of, f, x].map(|it| self.s.graph[it].term);
            let all = lambdas.get(&s.classes.root(f)).into_iter().flatten();
            let arguments = spine.iter().map(|&it| s.graph.parts(it)[1]);
            let call = self.tc.app(function, &[argument]);
            let declared = crate::fields::declared_record(self.tc.m, ty);
            let declared = crate::fields::declared_record(tc.m, ty);
            let element = *known.entry(ty).or_insert_with(|| self.only_element(ty));
            let form = self.read(v, ty);
            let function =
            let function = self.tc.mk(Node::The(of, function));
            let it = &self.s.graph[n];
            let it = self.tc.m.node(self.s.graph[*n].term);
            let mut arguments = arguments.chain(fields.iter().copied());
            let mut literal = |n: Id| {
            let n = self.s.graph.order[k];
            let neutral = matches!(it.shape, Shape::App | Shape::Proj(_))
            let new = seen.insert(s.classes.root(class));
            let new = self.s.late.called.insert([f, x]);
            let Ok(ty) = self.tc.infer(self.cx, call) else {
            let others = calls.entry(of).or_default();
            let own = arguments.any(|it| cubical.contains(&s.classes.root(it)));
            let parts = s.graph.parts(n).iter().map(|&it| literal(it));
            let private = declared.and_then(|r| crate::fields::private_field(self.tc, r));
            let private = declared.and_then(|r| crate::fields::private_field(tc, r));
            let s = &self.s;
            let Shape::Proj(label) = s.graph[n].shape else {
            let shows = |k: usize| {
            let Some((_, _, own)) = self.tc.m.record_fields(ty) else {
            let Some(of) = self.type_of(f).filter(|_| new) else {
            let spine = Vec::from_iter(std::iter::successors(Some(n), function));
            let ty = if ty == Val::DEAD {
            let ty = self.ty(n);
            let ty = self.ty(of);
            let ty = tc.m.force(ty);
            let v = self.tc.m.app(function, argument);
            let v = self.val(of);
            let whole = parts.collect::<Option<Vec<_>>>().and_then(|parts| {
            matches!(
            others[usize::from(own)].push(n);
            return false;
            return Ok(());
            return Ok(());
            self.comes_to(form, Shape::App, &[f, x]);
            self.comes_to(whole, Shape::Con(c), parts);
            self.computes(a, b);
            self.laws_look_again();
            self.shares.anew(true);
            self.shares.ran_out = false;
            Self::compares_forms_of_the_cube,
            Self::folds_literals,
            Self::joins_only_elements,
            Self::reads_all_fields,
            Self::writes_records_out,
            Shape::Con(c) => {
            tc.m.only_element(depth, ty).filter(|_| private.is_none())
            tc.m.record_fields(ty)?;
            unions = self.s.classes.unions;
            use Node::*;
            while cc.calls_lambdas() {
            whole.is_none()
            {
            |cc| _ = cc.joins_if_they_convert(cc.goal.sides, SMALL),
            || self.tc.follows().any(Follows::A_READING)
            || self.tc.leaves_out_a_try()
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
            } else {
            });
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
        !all.is_empty()
        (s.late.to_fold).extend(s.graph.order[from..].iter().filter_map(of_a_bound_sort));
        (self.shares, self.s.laws.broken_off) = told;
        // (parts come first, so a tower folds in one pass)
        ];
        all.retain(|&(n, c, x)| {
        calls.flat_map(each).collect()
        clippy::disallowed_methods,
        for &[f, x] in &all {
        for (k, &b) in all.iter().enumerate() {
        for (k, &it) in parts.iter().enumerate() {
        for k in std::mem::replace(&mut self.s.late.typed, upto)..upto {
        for n in near {
        for n in s.graph.ids() {
        for n in s.graph.ids() {
        for n in self.s.graph.ids() {
        for of in subjects {
        if !std::mem::replace(&mut self.s.laws.of_records, true) {
        if one {
        if pairs.is_empty()
        if self.s.classes.same(a, b) || !self.s.late.compared.insert([a, b]) {
        if self.s.late.in_vain == now || self.calls_of_lambdas().is_empty() {
        if self.s.laws.peeled.insert(whole) {
        let ([s, t], [u, v]) = (both.map(|it| self.ty(it)), both.map(|it| self.val(it)));
        let (mut all, mut known) = (std::mem::take(&mut s.late.to_fold), Map::default());
        let (mut calls, mut pairs) = (Map::<_, [Vec<Id>; 2]>::default(), Vec::new());
        let (mut near, mut cubical, mut applied) = (Vec::new(), Set::default(), Set::default());
        let (mut subjects, mut labels) = (Vec::new(), Map::<Id, Vec<Name>>::default());
        let (mut todo, mut seen) = (self.goal.sides.to_vec(), Set::default());
        let (mut unions, began) = (self.s.classes.unions, self.tc.steps());
        let (s, m) = (&mut self.s, &*self.tc.m);
        let (s, mut lambdas) = (&self.s, Map::<Id, Vec<Id>>::default());
        let (s, terms) = (&self.s, self.tc.m.terms);
        let (v, ty) = (self.tc.m.con_value(c, &values), self.ty(n));
        let all = self.calls_of_lambdas();
        let all = self.s.graph.order.iter().copied().filter(of_the_cube);
        let all = Vec::from_iter(all.take(FORMS_OF_THE_CUBE));
        let before = self.s.clone();
        let bound = [Extension::Nat, Extension::Char, Extension::String];
        let bound = bound.map(|x| (x, self.tc.m.literal_sort(x)));
        let calls = s
        let convert = |tc: &mut Tc| tc.m.conv_ty(depth, s, t) && tc.m.conv(depth, s, u, v);
        let depth = may.then_some(self.cx.depth)?;
        let depth = self.cx.depth as usize;
        let each = |&n: &Id| {
        let from = std::mem::replace(&mut s.late.sorted, s.graph.order.len());
        let looks: [fn(&mut Self); 6] = [
        let marks = self.tc.marks();
        let may = ty.waits() || matches!(self.tc.m.kind_of(ty), Some(Kind::Record | Kind::RecTy));
        let mut known = Map::default();
        let now = Some((self.s.graph.len(), self.s.classes.unions));
        let of_a_bound_sort = |&n: &Id| match s.graph[n].shape {
        let of_the_cube = |n: &Id| {
        let one = self.convert([a, b], steps);
        let pairs = self.calls_with_cubical_arguments();
        let s = &self.s;
        let seen = self.tc.a_later_step(steps, work);
        let told = (self.shares.clone(), self.s.laws.broken_off);
        let upto = self.s.graph.order.len();
        let v = self.tc.m.literal(x, v)?;
        let values = Vec::from_iter(parts.iter().map(|&it| self.val(it)));
        let whole = self.read(v, ty);
        match self.tries(Self::late) {
        near.retain(|n| s.graph[*n].whole || !applied.contains(n));
        near.sort();
        Ok(())
        Ok(())
        one
        pairs
        pairs.sort();
        reason = "bindings are in the key of the session"
        s != Val::DEAD && t != Val::DEAD && self.look(steps, convert) == Some(true)
        seen
        self.joined()
        self.look(AT_A_GLANCE, |tc| {
        self.s.late.has_run = true;
        self.s.late.has_run = true;
        self.s.late.in_vain = now;
        self.s.late.to_fold = all;
        self.shares.gets_back(Bound::StepsOfLaws);
        self.tc.put_back(marks);
        self.tc.spend(all.len() as u64 / 8);
        self.tc.spend(self.s.graph.len() as u64 / 8);
        self.tries_aside(FOR_LAMBDAS.min(self.tc.room() / 2), |cc| {
        self.tries_aside(self.tc.for_a_step(u64::MAX), |cc| {
        Some(whole)
        while !(self.close() || looks.iter().any(|look| (look(self), self.close()).1)) {
        while let Some(class) = todo.pop() {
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
        }
        }
        }
        }
        }
        }
        }
        }
        })
        });
        })?
        })?;
        };
        };
        };
    #[expect(
    )]
    /// A call of what equals a λ computes.
    /// A constructor of numbers, characters or texts over what equals literals is a literal.
    /// A look that may be broken off, which is not told.
    /// A term of a record type whose class has each of its projections in sight is the record of these.
    /// Each application whose function equals a λ, by that and its argument, if it is new.
    /// Each term of a record type that has one element is that element.
    /// how many have been looked through for constructors of numbers, characters and texts, and those of these that equal no literal yet
    /// how many terms have had a look at their types
    /// it has run
    /// Joins the two if they convert within these steps. Each pair is asked once.
    /// Lines and tubes are read as they are written, so two calls of one function may differ in spelling alone.
    /// Of a record type that has one element, which the author could write: that element.
    /// Pairs of calls of which one has such an argument, among the terms to which classes and parts lead from the goal's sides; the goal's own first.
    /// pairs that were compared, and λs with the arguments at which they were called
    /// The literal that the constructor makes of these, if they are of the types that its application `n` asks for.
    /// The looks, with cheap computing after each gain. Whether the sides are joined.
    /// The same, with its proof. If that is ill typed nothing is left behind, so that other means may find another.
    /// the terms and unions that there were when the calls of λs last came to nothing
    /// Whether the two are seen to convert within these steps.
    /// Whether there was such a call. It ends where the sides are joined.
    called: Set<[Id; 2]>,
    compared: Set<[Id; 2]>,
    fn calls_lambdas(&mut self) -> bool {
    fn calls_of_lambdas(&self) -> Vec<[Id; 2]> {
    fn calls_with_cubical_arguments(&self) -> Vec<[Id; 2]> {
    fn compares_forms_of_the_cube(&mut self) {
    fn folded(&mut self, n: Id, (c, x): (ConId, Extension), parts: &[Id]) -> Option<Id> {
    fn joins_if_they_convert(&mut self, [a, b]: [Id; 2], steps: u64) -> bool {
    fn joins_only_elements(&mut self) {
    fn look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Tc) -> T) -> Option<T> {
    fn only_element(&mut self, ty: Val) -> Option<Tm> {
    fn reads_all_fields(&mut self) {
    fn writes_records_out(&mut self) {
    in_vain: Option<(usize, u32)>,
    pub fn by_lambdas(&mut self) -> Result<(), Came> {
    pub fn convert(&mut self, both: [Id; 2], steps: u64) -> bool {
    pub fn folds_literals(&mut self) {
    pub fn last_try(&mut self) -> Result<(), Came> {
    pub fn late(&mut self) -> bool {
    pub fn tries_late(&mut self) -> Result<(), Came> {
    pub has_run: bool,
    sorted: usize,
    to_fold: Vec<(Id, ConId, Extension)>,
    typed: usize,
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
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What needs records or a look by conversion. It comes late, since it can change the way of a proof that the earlier means find.
/// How many compositions and partial elements are held against each other.
/// The steps after which no further round of looks is begun.
/// The steps for one pair of applications with cubical arguments, and those after which no pair is begun.
/// The steps for the calls of λs.
/// The steps in which to see that a type has one element.
const AT_A_GLANCE: u64 = 1_000;
const FOR_A_PAIR: [u64; 2] = [50_000, 100_000];
const FOR_LAMBDAS: u64 = 250_000;
const FOR_THE_ROUNDS: u64 = 250_000;
const FORMS_OF_THE_CUBE: usize = 12;
impl Cc<'_, '_, '_> {
pub struct Late {
use antt_tree::call::Follows;
use antt_values::globals::Extension;
use antt_values::{Binder, ConId, DIM, Kind, Map, Name, Node, Set, Tm, Val};
use crate::Tc;
use super::Cc;
use super::graph::{Id, Met, Place, Shape};
use super::means::Came;
use super::shares::{Bound, SMALL};
}
}
