// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of declared constructors: fields, targets, dimensions (s4 §4.9).

use crate::data::{At, Con, Field, Sig, Tele, not_explicit};
use crate::seal::First;
use crate::skeleton::Implicit;
use crate::unify::Compared;
use crate::wait::{Late, Role, Site};
use crate::{Called, Cx, El, Goal, Out, Res};
use antt_tree::finding::parts::{NeverInferred, NoPathType, TargetsFault};
use antt_tree::finding::{
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, ImplicitNotDetermined,
    NestedRecursion, NotASignature, NotStrictlyPositive, Thing, TypeMismatch,
};
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{Arg, ArgKind, Binder, BinderKind, Label, Marks, Tm as Text, TmId, Var};
use antt_tree::{Finding, Item, Place};
use antt_values::{DefId, Held, Lenv, Level, Scope, Val, View};

/// What a path type's definition has at its places.
struct Shape {
    family: usize,
    ends: [usize; 2],
    universe: Level,
}

impl El<'_, '_> {
    /// An argument that the text leaves out.
    pub fn left_out_here(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        head: Thing,
        place: crate::skeleton::Implicit,
    ) -> Res<Out> {
        let (binder, by_result) = (crate::call::binder(place.name, place.instance), false);
        let origin = BlankOrigin::Implicit {
            head,
            binder,
            by_result,
        };
        let out = match place.instance {
            true => self.look_up(cx, ty, at, (head, place.name), None)?,
            false => self.blank(cx, ty, at, origin, Role::Free).1,
        };
        let told = match head {
            Thing::OwnCon(..) => BlankOrigin::Field {
                con: head,
                field: binder,
            },
            _ => origin,
        };
        self.hover(cx, || crate::hover::Noted::LeftOut(at, told, out.tm));
        Ok(out)
    }

    /// The arguments, which are taken off `args`, for the places up to the first explicit one that has none. None: an implicit one is
    /// left out.
    pub fn assigned(
        &mut self,
        places: &[Option<Implicit>],
        args: &mut &[Arg],
    ) -> Vec<Option<TmId>> {
        let each = |&place: &Option<Implicit>| {
            let given = match (place, args.first().map(|a| a.kind)) {
                (Some(place), Some(ArgKind::Named(it, e))) => {
                    ((self.name(it.label.name), it.instance) == (place.name, place.instance))
                        .then_some(e)
                }
                (Some(_), _) => None,
                (None, Some(ArgKind::Explicit(e))) => Some(e),
                _ => return None,
            };
            *args = &args[usize::from(given.is_some())..];
            Some(given)
        };
        places.iter().map_while(each).collect()
    }

    /// `X p̄ ē`, where `X` is sort number `of` and the parameters are those of sort number `under` (s4 §4.9): the indices.
    pub fn target(&mut self, sig: &Sig, cx: Cx, (under, of): (u32, u32), t: TmId) -> Res<Vec<Out>> {
        let (mut args, at) = (&self.tree[self.head_and_args(t).1], self.tree.at(t));
        let (it, own) = (&sig.sorts[of as usize], &sig.sorts[under as usize].params);
        let (sort, indices) = (
            Thing::Decl(it.d),
            it.places.implicit.iter().filter(|p| p.is_none()).count() as u32,
        );
        let wrong = |fault| {
            NotASignature::TargetNotAsDeclared {
                sort,
                indices,
                fault,
            }
            .at(at)
        };
        if let Some(arg) = args.iter().find(|a| matches!(a.kind, ArgKind::Levels(_))) {
            return Err(NotASignature::TargetTakesNoLevels { sort }.at(arg.upto));
        }
        let shared = own.tele.len() - own.vars.len();
        let params = self.assigned(&own.places.implicit[shared..], &mut args);
        let (after, written) = (args, self.assigned(&it.places.implicit, &mut args));
        if let Some(&Arg {
            kind: ArgKind::Named(label, _),
            ..
        }) = args.first()
        {
            let (name, mut all) = (
                self.name(label.label.name),
                own.places
                    .implicit
                    .iter()
                    .chain(&it.places.implicit)
                    .flatten(),
            );
            if all.any(|p| p.name == name && p.instance != label.instance) {
                let binder = crate::call::binder(name, !label.instance);
                return Err(TypeMismatch::InOtherBrackets {
                    binder,
                    binds: false,
                }
                .at(label.label.at));
            }
        }
        if params.len() < own.vars.len() {
            return Err(wrong(TargetsFault::Parameter {
                nth: (shared + params.len()) as u32 + 1,
            }));
        }
        if written.len() < it.indices.len() || !args.is_empty() {
            let named = after.iter().any(|a| matches!(a.kind, ArgKind::Named(..)));
            return Err(wrong(TargetsFault::Indices {
                given: after.len() as u32,
                named,
            }));
        }
        for ((&x, e), nth) in own.vars.iter().zip(params).zip(shared as u32 + 1..) {
            let own = |e| matches!(self.tree[e], Text::Var(y) if y == x);
            if let Some(e) = e.filter(|&e| !own(e) || self.built_as_a_dimension(e)) {
                return Err(NotASignature::ParameterOfATargetNotUniform { nth }.at(self.tree.at(e)));
            }
            e.into_iter().for_each(|e| self.mark_read(e));
        }
        self.mark_read(t);
        let list = self.m.cut(cx.k.env.list, own.tele.len() as u32);
        let (mut scope, mut all) = (Scope { list, ..cx.k.env }, Vec::new());
        let mut late = Vec::new();
        for ((e, &(_, (_, ty))), &place) in written
            .into_iter()
            .zip(&it.indices)
            .zip(&it.places.implicit)
        {
            let ty = self.m.eval_in(scope, ty);
            let out = match (e, place) {
                (Some(e), _) => self.check(cx, e, Goal::wanted(ty))?,
                // (the later indices may tell its type)
                (_, Some(it)) if it.instance && self.first_open(ty).is_some() => {
                    let (b, out) = self.blank(cx, ty, at, BlankOrigin::StandIn, Role::Instance);
                    late.push((b, ty, it.name));
                    out
                }
                _ => self.left_out_here(cx, ty, at, sort, place.expect("implicit"))?,
            };
            scope = self.m.push_on(scope, out.val);
            all.push(out);
        }
        for (b, ty, name) in late {
            let found = self.look_up(cx, ty, at, (sort, name), self.m.solution(b))?;
            if self.is_open(b) {
                self.fill(b, found);
                self.settle()?;
            }
        }
        Ok(all)
    }

    pub fn own_sort(&self, sig: &Sig, head: TmId) -> Option<u32> {
        let found = |d| sig.sorts.iter().position(|s| s.d == d);
        match self.tree[head] {
            Text::Sibling(d) => found(d).map(|k| k as u32),
            _ => None,
        }
    }

    /// `(ȳ : B̄) → X p̄ ē`
    fn recursive_field(
        &mut self,
        sig: &mut Sig,
        mut cx: Cx,
        under: u32,
        mut t: TmId,
    ) -> Res<Field> {
        let mut doms = Tele::new();
        while let Text::Pi(binders, cod) = self.tree[t] {
            self.mark_read(t);
            for &b in &self.tree[binders] {
                let at = self.tree.at(b.ty);
                if b.kind != BinderKind::Explicit {
                    let (binder, written) = (
                        self.names_of_binder(b)[0].map(Thing::Var),
                        not_explicit(b.kind),
                    );
                    return Err(NotASignature::BinderOfARecursiveFieldNotExplicit {
                        binder,
                        written,
                    }
                    .at(at));
                }
                if self.names_a_member(b.ty) {
                    return Err(NotStrictlyPositive::LeftOfAnArrow.at(at));
                }
                let refuse = |argument, argument_is, ty| {
                    ExpectedType::ArgumentOfARecursiveFieldInNoUniverse {
                        argument,
                        argument_is,
                        ty,
                    }
                };
                doms.extend(self.kan_binder(&mut cx, b, sig, refuse)?);
            }
            t = cod;
        }
        let head = self.head_and_args(t).0;
        if let Some(sort) = self.own_sort(sig, head) {
            let indices = self
                .target(sig, cx, (under, sort), t)?
                .iter()
                .map(|it| (cx.k, it.tm))
                .collect();
            return Ok(Field::Rec {
                doms,
                sort,
                indices,
            });
        }
        let negative = |t| match self.tree[t] {
            Text::Pi(binders, _) => self.tree[binders]
                .iter()
                .find(|b| self.names_a_member(b.ty)),
            _ => None,
        };
        if let Some(b) = self
            .find_text(t, |t| negative(t).is_some())
            .and_then(negative)
        {
            return Err(NotStrictlyPositive::LeftOfAnArrow.at(self.tree.at(b.ty)));
        }
        let operator = self.tree.marks(t).has(Marks::OPERATOR);
        let named = if operator { t } else { head };
        let (written, at) = (self.tree.at(t), self.tree.at(named));
        let a_type = match self.tree[head] {
            Text::Global(g, _) | Text::FromOutside(g) => matches!(
                self.looks.row(g).kernel,
                Kernel::Sort(_) | Kernel::Record(_) | Kernel::Def(_) | Kernel::Sealed(_)
            ),
            it => matches!(
                it,
                Text::Var(_) | Text::Times(_) | Text::Ext(..) | Text::Sub(..)
            ),
        };
        Err(match a_type {
            true => (NestedRecursion::InsideAnotherType { written }.at(at)).in_text(Some(named)),
            false => NotASignature::NotAFieldsForm { written }.at(at),
        })
    }

    /// What is wrong with dimensions that stand in a telescope; `later`: the binders from the first dimension on.
    fn misplaced_dimension(&self, later: &[Binder], cod: TmId) -> Finding {
        use NotASignature::*;
        let (first, dim) = (later[0], |b: &Binder| matches!(self.tree[b.ty], Text::I));
        let names = |all: &[Var]| Vec::from_iter(all.iter().map(|&x| Thing::Var(x)));
        let named = Vec::from_iter(later.iter().flat_map(|b| names(&self.tree[b.vars])));
        let (dimension, dimension_at) = (
            names(&self.tree[first.vars]).first().copied(),
            (self.tree[first.vars].first()).map_or(self.tree.at(first.ty), |&i| self.tree[i].at),
        );
        if let Some(b) = later.iter().find(|b| b.kind != BinderKind::Explicit) {
            let (binder, written) = (
                names(&self.tree[b.vars]).first().copied(),
                not_explicit(b.kind),
            );
            return DimensionNotExplicit {
                binder,
                written,
                is_a_dimension: dim(b),
            }
            .at(self.tree.at(b.ty));
        }
        if let Some(b) = later.iter().find(|b| !dim(b)) {
            return FieldAfterADimension {
                dimension,
                dimension_at,
            }
            .at(self.tree.at(b.ty));
        }
        match self.tree[cod] {
            Text::Pi(..) => FieldAfterADimension {
                dimension,
                dimension_at,
            },
            _ if first.vars.is_empty() => DimensionNotNamed { dimension_at },
            Text::Ext(inner, ..) => DimensionsInSeveralTelescopes {
                outer: named,
                inner: names(&self.tree[inner]),
            },
            Text::Sub(..) => BoundaryInParentheses { dimensions: named },
            _ => DimensionsWithoutABoundary { dimensions: named },
        }
        .at(self.tree.at(cod))
    }

    pub fn constructor(
        &mut self,
        sig: &mut Sig,
        mut cx: Cx,
        sort: u32,
        name: Label,
        mut t: TmId,
    ) -> Res<Con> {
        let (places, fields, indices, dims, boundary, faces_at) = Default::default();
        let mut con = Con {
            name,
            sort,
            fields,
            places,
            indices,
            dims,
            boundary,
            faces_at,
        };
        let declared = Thing::Decl(sig.sorts[sort as usize].d);
        while let Text::Pi(binders, cod) = self.tree[t] {
            self.mark_read(t);
            for (k, &b) in self.tree[binders].iter().enumerate() {
                if let Text::I = self.tree[b.ty] {
                    return Err(self.misplaced_dimension(&self.tree[binders][k..], cod));
                }
                let (names, mut last) = (self.names_of_binder(b), None::<First>);
                if !self.names_a_member(b.ty) {
                    let refuse =
                        |field, field_is, ty| ExpectedType::FieldOfAConstructorInNoUniverse {
                            field,
                            field_is,
                            ty: Some(ty),
                        };
