// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The judgments (matches 2, 19.2). None solves a blank.

use super::{Judge, K, V, X};
use crate::unify::Asked;
use crate::wait::On;
use antt_matches::sem::*;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::shape::referent;
use antt_values::{
    ConId, DefId, Kind, Lenv, Levels, Machine, Name, Node, Open, Scope, Tag, Tm, Val, View,
};

impl Judge<'_, '_, '_> {
    pub fn answer(&mut self, asked: Asked) -> Ask<bool> {
        match asked {
            Asked::Yes => Ok(true),
            Asked::No => Ok(false),
            Asked::Waits(on) => self.waits(on),
        }
    }

    pub fn converts(&mut self, ty: Option<Val>, a: Val, b: Val) -> Ask<bool> {
        self.going()?;
        let (ty, a, b) = (ty.map(|ty| self.amb(ty)), self.amb(a), self.amb(b));
        if a == b {
            return Ok(true);
        }
        let mut asked = self.el.ask(self.cx, ty, a, b);
        // (a blank at an empty type is given no element, so it is waited for)
        let m = &mut *self.el.m;
        if asked == Asked::Yes
            && !m.reads_empty_types
            && m.open_in(a).max(m.open_in(b)) == Open::Terms
        {
            m.reads_empty_types = true;
            if let waits @ Asked::Waits(_) = self.el.ask(self.cx, ty, a, b) {
                asked = waits;
            }
            self.el.m.reads_empty_types = false;
        }
        self.answer(asked)
    }

    /// The head form, which is not stuck on a blank.
    pub fn head(&mut self, v: Val) -> Ask<Val> {
        self.going()?;
        let v = self.amb(v);
        let v = self.el.m.former(v);
        match self.el.m.blocker(v) {
            Some(b) => self.waits(On::Blank(b)),
            None => Ok(v),
        }
    }

    pub fn one_element(&mut self, ty: Val) -> Ask<bool> {
        let outer = std::mem::replace(&mut self.el.m.reads_empty_types, true);
        let one = self.scope(|j| {
            let [x, y] = [(); 2].map(|()| j.binder(ty, Hint::Nothing).1.val);
            j.converts(Some(ty), x, y)
        });
        self.el.m.reads_empty_types = outer;
        one
    }

    /// Values along a telescope that stands under `before`, each with its type.
    pub fn typed(
        &mut self,
        lv: Lenv,
        before: &[Val],
        tele: &[Tm],
        values: &[Val],
    ) -> Vec<Typed<V>> {
        let all = [before, values].concat();
        let each = |(k, (&ty, &value)): (usize, (&Tm, &Val))| {
            let ty = self
                .el
                .m
                .later_with(Scope::empty(lv), &all[..before.len() + k], ty);
            Typed {
                value: value.into(),
                ty: ty.into(),
            }
        };
        tele.iter().zip(values).enumerate().map(each).collect()
    }

    pub fn type_head(&mut self, ty: Val) -> Ask<TypeHead<K>> {
        if let Some((at, t)) = self.rest_of_a_method(ty)
            && let Node::Pi(dom, _) = self.el.m.node(t)
        {
            self.going()?;
            let dom = self.el.m.eval_in(at, dom);
            let dom = Dom::Term(self.amb(dom).into());
            return Ok(TypeHead::Pi { dom, cod: ty });
        }
        let ty = self.by_its_clauses(ty);
        let ty = self.head(ty)?;
        let m = &mut *self.el.m;
        Ok(match m.view(ty) {
            View::Type(_) => TypeHead::Universe,
            View::Interval | View::CofSort | View::ProofSort(_) => TypeHead::Former,
            View::Data(d, sort, lv, all) => {
                let (params, tele, all) = (&m.data(d).params, m.tele(ty, INDICES), all.to_vec());
                let (ps, indices) = all.split_at(params.len());
                TypeHead::Data {
                    sort: (d, sort),
                    levels: m.terms.levels(lv.levels()).to_vec(),
                    indices: self.typed(lv, ps, tele, indices),
                    ps: self.typed(lv, &[], params, ps),
                }
            }
            view @ (View::Record(..) | View::RecTy(..)) => {
                let fields = m.terms.labels(m.labels(ty)).to_vec();
                let (of, len) = (TeleOf::Record(ty.into()), fields.len());
                let declared = match view {
                    View::Record(r, lv, ps) => {
                        let params = &m.record(r).params;
                        Some((r, self.typed(lv, &[], params, &ps.to_vec())))
                    }
                    _ => None,
                };
                let tele = Tele { of, len };
                TypeHead::Record {
                    fields,
                    tele,
                    declared,
                }
            }
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let dom = match m.view(dom) {
                    View::Interval => Dom::Dimension,
                    View::CofSort => Dom::Cofibration(dom.into()),
                    View::ProofSort(face) => Dom::Proof(dom.into(), face),
                    _ => Dom::Term(dom.into()),
                };
                TypeHead::Pi { dom, cod: ty }
            }
            View::Ext(dims, ..) => TypeHead::Ext {
                dims: dims as usize,
            },
            View::Sub(..) => TypeHead::Subtype,
            _ => TypeHead::Stuck,
        })
    }

    /// A variable of the match, or a path of projections on one, as it stands.
    fn as_a_component(&self, mut v: Val) -> Option<(X, Vec<Name>)> {
        let mut path = Vec::new();
        while self.kind(v)? == Kind::Proj {
            path.push(Name(self.el.m.aux(v)));
            v = self.el.m.part(v, 0);
        }
        path.reverse();
        let x = self
            .own_at(self.el.m.aux(v))
            .filter(|_| v.tag() == Tag::Var)?;
        Some((x, path))
    }

    pub fn value_head(&mut self, Typed { value, ty }: Typed<V>) -> Ask<ValueHead<K>> {
        let (v, ty) = (self.head(value.val)?, self.head(ty.val)?);
        if let Some(written) = self.as_written(value, v, ty) {
            return Ok(written);
        }
        let found = |(x, path): (X, Vec<Name>)| match path.is_empty() {
            true => ValueHead::Variable(x),
            false => ValueHead::Component { of: x, path },
        };
        if let View::CofVar(x) = self.el.m.view(v) {
            return Ok(self.own_at(x).map_or(ValueHead::Other, ValueHead::Variable));
        }
        if let Some(it) = self.as_a_component(v) {
            return Ok(found(it));
        }
        match self.kind(ty) {
            Some(Kind::Data) => match self.kind(v) {
                Some(Kind::PathCon) => {
                    let (con, (_, fields, dims)) =
                        (ConId(self.el.m.aux(v)), self.el.m.path_parts(v));
                    Ok(self.path_con_head(
                        con,
                        ty,
                        fields.iter().chain(dims.iter()).map(V::from).collect(),
                    ))
                }
                _ if v.neutral() || v.tag() == Tag::Obj => Ok(ValueHead::Other),
                _ => {
                    let (con, fields) = self.el.m.as_con(v).expect("a constructor");
                    let fields = self.fields_at(con, ty, &fields.to_vec());
                    Ok(ValueHead::Con { con, fields })
                }
            },
            Some(
                Kind::Pi
                | Kind::Record
                | Kind::RecTy
                | Kind::Ext
                | Kind::Sub
                | Kind::V
                | Kind::HComType,
            ) => Ok(self.up_to_eta(v, ty)?.map_or(ValueHead::Other, found)),
            _ => Ok(ValueHead::Other),
        }
    }

    /// A path constructor is a head only at dimensions of the match's own.
    fn path_con_head(&mut self, con: ConId, ty: Val, all: Vec<V>) -> ValueHead<K> {
        let (fields, dims) = all.split_at(self.con_decl(con).fields.len());
        if !dims
            .iter()
            .all(|r| r.val.atom().is_some_and(|x| self.own_at(x).is_some()))
        {
            return ValueHead::Other;
        }
        let typed = self.fields_at(con, ty, &super::vals(fields));
        let types = typed
            .iter()
            .map(|it| it.ty)
            .chain(std::iter::repeat(Val::INTERVAL.into()));
        let fields = all
            .iter()
            .zip(types)
            .map(|(&value, ty)| Typed { value, ty })
            .collect();
        ValueHead::PathCon { con, fields }
    }

    pub fn fields_at(&mut self, con: ConId, ty: Val, fields: &[Val]) -> Vec<Typed<V>> {
        let (lv, ps) = (
            Lenv::of(self.el.m.part(ty, 0)),
            self.el.m.params(ty).to_vec(),
        );
        let tele = self.el.m.tele(ty, self.el.m.con_ref(con).at);
        self.typed(lv, &ps, tele, fields)
    }

    /// The variable or component that `v` is by η. It heads what `v` comes to at the first part of the type that has no η.
    fn up_to_eta(&mut self, v: Val, ty: Val) -> Ask<Option<(X, Vec<Name>)>> {
        let depth = self.cx.depth();
        let Some(mut spine) = self.scope(|j| j.first_part(v, ty))? else {
