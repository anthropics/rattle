





















                        && (target.iter().zip(&other.1)).any(|(a, b)| apart(r, *a, *b))
                        .is_some_and(|ty| self.is_a_proposition(r, free, ty))
                        continue;
                        || all.is_empty() && !bound
                    && r.reference(s.head).is_some_and(|it| (self.may_stay)(it.0))
                    (r.stuck_type_under(all.v, &s, k))
                    (r.stuck_type_under(w.v, &s, arguments)).is_some_and(|ty| self.is_a_proposition(r, free, ty))
                    // (literals, or under no binder nothing)
                    all
                    if its.is_some_and(|it| natives.scalar(it).is_some())
                    let all = Vec::from_iter(cons.filter(|it| it.0.sort == sort).map(|it| it.1));
                    let cod = r.m.pi_cod(ty, x);
                    let cons = r.m.data(d).cons.iter().zip(0..);
                    let ends = r.m.run_of(&vec![end; n as usize]);
                    let its = natives.ext_of_data(DataId(r.m.outer_id(d.0).1));
                    let natives = r.g.native_bindings();
                    let s = r.spine(w.v);
                    None
                    r.m.on_a_face(ty, ends).is_some()
                    r.steps() <= self.until.get()
                    return (w, (!inside).then_some(arguments));
                    return false;
                    return true;
                    self.holds(r, free + 1, cod, set)
                    self.stayed.set(true);
                    Some(&Frame::Elim(it)) if stuck.iter().any(|other| r.same_eliminator(it, other.1)));
                    Some((k, *it))
                    Some((terms.tag(a) + terms.tag(b), field))
                    {
                    }
                && circle(r)
                && doms[..] == [at]
                && matches!(&con.fields[..], [x, y] if own(x) && own(y))
                && matches!(con.boundary[..], [[_, a], [_, b]] if spoke(a, b) || spoke(b, a))
                && matches!(Vec::from_iter(con.boundary.iter().map(end))[..], [Some(a), Some(b)] if a.0 != b.0 && a.1 != b.1)
                && self.is_a_proposition(r, free, ty)
                && terms.loose(at) == 0
                && unindexed(sort)
                && unindexed(sort)
                (Node::Eq(a, b), Some(field @ (1 | 2))) => {
                (told.contains(&vars[k]) || self.holds(r, after, ty, set)).then_some(())?;
                (types.into_iter()).all(|field| self.holds(r, after, field, set))
                .all(|(ty, free)| self.holds(r, free, ty, true))
                .borrow_mut()
                .enumerate()
                .extend(asked.map(|it| (it, answer)));
                .filter(|it| info.recs[it.0].is_none())
                .into_iter()
                .then_some(())?;
                [Field::Ext(at), Field::Rec { doms, sort, .. }] => (2, *at, doms, *sort),
                [Field::Rec { doms, sort, .. }, Field::Ext(at)] => (1, *at, doms, *sort),
                _ => None,
                _ => return false,
                _ => return false,
                _ if ty.stuck() || r.steps() > until => return false,
                continue;
                continue;
                if (inside || waits && proves(r))
                if let Frame::Elim(it) = it {
                if x.0 != y.0 {
                if x.tag() != Tag::Var {
                let after = free + fields.len() as u32;
                let after = free + types.len() as u32;
                let apart = |other: &(_, Vec<Val>)| {
                let arguments = s.arguments();
                let at = r.m.eval_with(given, &[], at);
                let at = r.m.force(at);
                let dims = r.m.run_of(&Vec::from_iter((free..free + n).map(Val::dim)));
                let dom = r.force(dom).v;
                let dom = r.m.pi_dom(ty);
                let dom = r.m.pi_dom(ty);
                let family = r.m.family(ty, dims);
                let fields = fields_of(r, free, ty, which);
                let mut others = targets.iter().filter(|(s, _)| *s == con.sort);
                let mut told = |end| {
                let opened = r.force(dom).v;
                let proves = |r: &mut Reader<'_, '_>| {
                let s = r.spine(w.v);
                let set = set || told(Val::ZERO) && told(Val::ONE);
                let types = fields_of(r, free, ty, FIELDS);
                let waits = matches!(s.frames.get(arguments),
                let x = r.m.variable(free, dom).1;
                let x = r.m.variable(free, opened).1;
                matches!(r.m.view(at), View::Data(it, ..) if matches!(&r.m.data(it).sorts[..], [one] if one.indices.is_empty()) && r.m.data(it).cons.iter().map(bare).eq([(0, 0, 0), (0, 1, 2)]))
                others.all(apart).then_some(())?;
                r.step();
                return (all, None);
                return false;
                return true;
                self.holds(r, free + n, family, set)
                stuck.iter().any(|&(k, _)| {
                todo.extend(fields.into_iter().map(|it| (it, after, bound)));
                todo.extend(x.1.iter().zip(y.1.iter()));
                todo.push((r.m.pi_cod(ty, x), free + 1, true));
                told = variables_told(r, target.clone());
                types.push(r.m.eval_with(given, &vars, t));
                vars.push(r.m.var(level as usize, types[vars.len()]));
                Vec::from_iter(info.target.iter().map(|&t| r.m.eval_with(given, &vars, t)));
                View::Data(d, sort, ..) => {
                View::Pi(..) => Vec::new(),
                View::RecTy(..) | View::Record(..) => vec![FIELDS],
                w = r.unfolding(w);
                x.tag() == Tag::Var && {
                {
                }
                }
                }
                }
                }
                }
                }
                } else {
                })
                };
                };
                };
            (con.sort, con.dims) == (sort, 1)
            (con.sort, s, con.dims) == (sort, sort, 1)
            (types, vars)
            (w, None)
            .and_then(|it| self.answers.borrow().get(it).copied())
            .as_ref()
            _ => false,
            _ => {}
            all_of_data: false,
            answers: Default::default(),
            for (&t, level) in tele.iter().zip(free..) {
            for (k, ty) in types
            for which in teles {
            if !r.m.same_literal(a, b) {
            if !set {
            if !takes_a_proof_apart {
            if former(r, ty).is_some_and(|it| !seen.insert((it, bound))) {
            if has_no_paths(r, x.0) {
            if let View::Pi(..) = r.m.view(ty) {
            if self.begins_at(r, free, |_| Some(ty)) {
            inside: false.into(),
            let (mut types, mut vars) = (Vec::new(), Vec::new());
            let (p, at, doms, s) = match &con.fields[..] {
            let (Some(x), Some(y)) = (r.m.as_con(a), r.m.as_con(b)) else {
            let (types, vars) = opened(r, &info.fields);
            let after = free + types.len() as u32;
            let all = r.force_full(v);
            let bare = |it: &Con| (it.fields.len(), it.dims, it.boundary.len());
            let circle = |r: &mut Reader<'_, '_>| {
            let end = |&[face, t]: &[_; 2]| match (terms.node(face), terms.var(t)) {
            let frames = s.frames.iter().enumerate();
            let mut told = Vec::new();
            let mut types = opened(r, &s.indices).0.into_iter().zip(free..);
            let own = |it: &Field| matches!(it, Field::Rec { doms, sort: s, .. } if *s == sort && doms.is_empty());
            let point = |t| matches!(terms.node(t), Node::App(f, &[x]) if [f, x].map(|t| terms.var(t)) == [Some(3 - p), Some(p)]);
            let s = r.spine(all.v);
            let spoke = |a, b| point(a) && !terms.mentions(b, p, p + 1);
            let takes_a_proof_apart = self.looking(r, |r| {
            let target =
            let teles = match r.m.view(ty) {
            let ty = r.m.force(ty);
            let ty = r.m.force(ty);
            may_stay,
            r.m.record_fields(ty).is_none_or(|it| !it.1.is_empty())
            r.step();
            return answer;
            return false;
            return None;
            return Some(());
            return Some(());
            self.answers
            stayed: false.into(),
            steps: 0.into(),
            stuck.extend(frames.filter_map(|(k, it)| {
            targets.push((con.sort, target));
            types
            until: 0.into(),
            View::Con(c, fields) if has_no_paths(r, c) => todo.extend(fields.iter()),
            View::Data(..) => self.holds_of_data(r, free, ty, set).is_some(),
            View::Ext(n, ..) => {
            View::Pi(..) => {
            View::RecTy(..) | View::Record(..) => {
            View::Sub(a, ..) => self.holds(r, free, a, set),
            View::Var(_) => told.push(v),
            while w.glued {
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
            }));
            });
            };
            };
            };
            };
            };
        !self.inside.get() && self.looking(r, |r| ty(r).is_some_and(|ty| begins(r, ty)))
        &self,
        &self,
        &self,
        &self,
        (decl.cons.iter().all(|con| con.dims == 0) && (set || !several)).then_some(())?;
        (ty, v): (Option<Val>, Val),
        // (once the steps have run out, only the no to the whole question is kept)
        // (the one value of a record type with no field is shorter than a call)
        // (the types of a telescope under the parameters, and its variables)
        // outside a proof: the eliminators that wait once all is computed
        _ => return None,
        answer
        earlier.push(r.m.var(free as usize + k, field));
        field
        for (con, info) in decl.cons.iter().zip(&decl.info().cons) {
        for s in &decl.sorts {
        free: u32,
        free: u32,
        free: u32,
        if !inside && w.glued {
        if decl.cons.iter().any(joins_any_two) {
        if let Some(answer) = asked
        if Machine::is_literal(a) && Machine::is_literal(b) {
        if r.steps() > self.until.get() {
        if set && decl.cons.iter().any(|con| is_a_spoke(r, con)) {
        if whole || r.steps() <= self.until.get() {
        it
        it
        let (decl, terms) = (r.m.data(d), r.m.terms);
        let (inside, mut w) = (self.inside.get(), r.force(v));
        let (mut todo, mut seen) = (vec![(ty, 0, false)], crate::hash::Set::new());
        let [a, b] = [a, b].map(|it| r.force(it).v);
        let answer = match r.m.view(ty) {
        let asked = former(r, ty).map(|it| (it, set));
        let before = r.steps();
        let before = self.inside.replace(true);
        let begins = |r: &mut Reader<'r, 'h>, ty| {
        let con = |it: Val| Machine::is_literal(it) || matches!(it.tag(), Tag::Con | Tag::Con0);
        let field = r.m.entry_type(ty, which, k, |_, j| earlier[j]);
        let given = r.m.push_all(Scope::empty(lv), r.m.params(ty).iter());
        let inside = |it: &Frame| matches!(it, &Frame::ExtApp(at) if r.m.parts(at).from(1).iter().all(|i| i.atom().is_some()));
        let is_a_spoke = |r: &mut Reader<'_, '_>, con: &Con| {
        let it = read();
        let it = self.inside(|| look(r));
        let joins_any_two = |con: &Con| {
        let last = s.frames.iter().rposition(|it| !inside(it));
        let mut stuck = Vec::new();
        let mut targets: Vec<(u32, Vec<Val>)> = Vec::new();
        let opened = |r: &mut Reader<'_, '_>, tele: &[antt_values::Tm]| {
        let s = r.spine(w.v);
        let several = (0..decl.sorts.len() as u32).any(several);
        let several = |s: u32| unindexed(s) && decl.cons.iter().filter(|c| c.sort == s).count() > 1;
        let ty = r.m.force(ty);
        let unindexed = |s: u32| decl.sorts[s as usize].indices.is_empty();
        let until = r.steps().saturating_add(16 * SHOWN_STEPS);
        let v = r.force(v).v;
        let View::Data(d, sort, lv, _) = r.m.view(ty) else {
        let w = Some(r.force(v)).filter(|w| w.glued)?;
        let whole = r.steps().saturating_add(SHOWN_STEPS) == self.until.get();
        look: impl FnOnce(&mut Reader<'r, 'h>) -> T,
        match r.m.view(v) {
        Proofs {
        r.step();
        r.step();
        r.step();
        r.stuck_type_under(w.v, &s, last.map_or(0, |k| k + 1))
        r: &mut Reader<'_, '_>,
        r: &mut Reader<'_, '_>,
        r: &mut Reader<'r, 'h>,
        r: &mut Reader<'r, 'h>,
        self.begins_at(r, free, |_| ty) || self.begins_at(r, free, |r| Proofs::type_of_a_call(r, v))
        self.holds(r, free, ty, false)
        self.inside.get()
        self.inside.get() || self.steps.get() > max_steps / 20
        self.inside.set(before);
        self.looking(r, |r| {
        self.stayed.get()
        self.steps.update(|n| n + r.steps().saturating_sub(before));
        self.until.set(r.steps().saturating_add(SHOWN_STEPS));
        Some(())
        true
        ty: impl FnOnce(&mut Reader<'r, 'h>) -> Option<Val>,
        v: Val,
        View::Data(d, sort, ..) => (d.0, sort, r.m.params(ty)),
        View::Record(id, _, params) => (id.0, 0, params),
        while let Some((ty, free, bound)) = todo.pop() {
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
        } else if con(a) && con(b) {
        })
        };
        };
        };
        };
        };
        };
    #[expect(clippy::disallowed_methods, reason = "the type holds it")]
    ) -> (Whnf, Option<usize>) {
    ) -> bool {
    ) -> bool {
    ) -> T {
    /// [`Self::inside`], for a look at what is a proof, or at which call stays.
    /// `v`, its calls opened up to one that stays. Outside a proof that is a lemma's call on which an eliminator waits, given with the number of its arguments.
    /// A data type with a path between any two of its values is a proposition. One with a spoke from one point to each point of every loop is a set.
    /// by a type former with its parameters, and whether a set is asked for
    /// data in which no proof lies is read to its end, whatever the room
    /// Else its declaration must have no paths, and its indices must lie in sets. It is then a set if
    /// For one reading. `may_stay`: whether a call of this definition may stay.
    /// given in a set, or a data type by [`Self::holds_of_data`].
    /// indices (the criterion of Gilbert, Cockx, Sozeau and Tabareau, "Definitional proof-irrelevance without K").
    /// Of a reading that met a limit: whether that was in a proof or in looking for one, or the looking had taken over a twentieth of `max_steps`.
    /// the count of steps at which the question in hand is given up
    /// the fields that are not recursive lie in sets. It is a proposition if the indices tell the constructors apart, and each such field is a proof or is determined by the
    /// the steps taken in [`Self::looking`]
    /// The type of `v`, if it is a call; of a point inside a path, the path's.
    /// Whether `ty` is a proposition by its shape or, with `set`, a set: a function type into one, a record type of such fields, a path with both ends
    /// Whether `v` is a proof or a point of one.
    /// Whether a proof begins at a value of the type `ty`. `free`: the first level that no variable has.
    /// Whether the closed type `ty` is made of data types, records and functions into these, none of them a proposition. No, if that takes long to tell.
    answers: RefCell<crate::hash::Map<(Vec<Val>, bool), bool>>,
    false
    fn holds(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val, set: bool) -> bool {
    fn holds_of_data(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val, set: bool) -> Option<()> {
    fn is_a_proposition(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val) -> bool {
    fn looking<'r, 'h, T>(
    inside: Cell<bool>,
    let (all, mut earlier) = (r.m.tele(ty, which).len(), Vec::new());
    let (id, sort, params) = match r.m.view(ty) {
    let former = [id, sort].map(|n| Val::nat(n.into()));
    let mut todo = vec![(a, b)];
    let mut told = Vec::new();
    let params = params.iter().map(|it| r.m.open(it));
    may_stay: &'a dyn Fn(DefId) -> bool,
    pub(crate) all_of_data: bool,
    pub(crate) fn a_call_has_stayed(&self) -> bool {
    pub(crate) fn broke_off_at_a_proof(&self, max_steps: u64) -> bool {
    pub(crate) fn is_one(
    pub(crate) fn new(may_stay: &'a dyn Fn(DefId) -> bool) -> Proofs<'a> {
    pub(super) fn begins_at<'r, 'h>(
    pub(super) fn data_holds_none(&self, r: &mut Reader<'_, '_>, ty: Val) -> bool {
    pub(super) fn inside<T>(&self, read: impl FnOnce() -> T) -> T {
    pub(super) fn is_inside(&self) -> bool {
    pub(super) fn opened(
    pub(super) fn type_of_a_call(r: &mut Reader<'_, '_>, v: Val) -> Option<Val> {
    r.m.con_of(con).1.cons.iter().all(|it| it.dims == 0)
    Some(Vec::from_iter(former.into_iter().chain(params)))
    stayed: Cell<bool>,
    steps: Cell<u64>,
    told
    until: Cell<u64>,
    Vec::from_iter((0..all).map(|k| {
    while let Some((a, b)) = todo.pop() {
    while let Some(v) = todo.pop() {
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
    }))
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The answer only chooses between two prints of one value.
//! Which calls a normal form leaves folded: those in a proof, a value of a type that is a proposition by its shape.
/// A declared type former with its parameters.
/// A proof is not computed: a call in it stays. So does the call of a lemma that a stuck eliminator takes apart.
/// The types of the fields of a record, or of the constructor of that number, each over variables for those before it.
/// The variables that stand in `todo` under constructors alone. No call is opened, here or in [`apart`].
/// Whether `a` and `b` have two constructors, or two literals, at one place.
/// Whether the constructors of the declaration are injective and disjoint on sight: none has a dimension.
fn apart(r: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
fn fields_of(r: &mut Reader<'_, '_>, free: u32, ty: Val, which: u32) -> Vec<Val> {
fn former(r: &mut Reader<'_, '_>, ty: Val) -> Option<Vec<Val>> {
fn has_no_paths(r: &mut Reader<'_, '_>, con: antt_values::ConId) -> bool {
fn variables_told(r: &mut Reader<'_, '_>, mut todo: Vec<Val>) -> Vec<Val> {
impl<'a> Proofs<'a> {
pub(crate) struct Proofs<'a> {
use antt_terms::syntax::{DataId, DefId};
use antt_text::readback::SHOWN_STEPS;
use antt_values::globals::{Con, Field};
use antt_values::{FIELDS, Machine, Node, Scope, Tag, Val, View};
use std::cell::{Cell, RefCell};
use super::read::{Frame, Reader, Whnf};
}
}
}
}
}
}
}
