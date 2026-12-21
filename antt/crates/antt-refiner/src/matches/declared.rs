// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: what may be read of them (matches 2.8, 19.5), and their telescopes at values (matches 19.4).

use super::{Judge, K, SortId, T, V, vals};
use crate::El;
use antt_matches::sem::*;
use antt_tree::rows::Kernel;
use antt_values::cube::FIELDS;
use antt_values::data::ConInfo;
use antt_values::hash::Map;
use antt_values::kept::{SHARED, of_item};
use antt_values::read::Way;
use antt_values::term::DIM;
use antt_values::{
    ConId, DataId, DefId, Held, Kind, Lenv, Level, Levels, Machine, Node, RecId, Ren, Scope, Tag,
    Tm, Val, globals,
};
use std::rc::Rc;

/// From so many fields on a method's type is read binder by binder.
const MANY: usize = 64;
/// The work of reading one place of a target, which is a tree where the value is a graph.
const A_PLACE: usize = 64;

impl<'h> Judge<'_, '_, 'h> {
    pub fn con_decl(&mut self, c: ConId) -> &'h globals::Con {
        self.el.m.con_of(c).2
    }

    fn con_info(&mut self, c: ConId) -> &'h ConInfo {
        self.el.m.con_of(c).3
    }

    /// What a declaration's texts are read under.
    pub fn lenv(&mut self, lv: &[Level]) -> Lenv {
        Lenv::new(self.levels(lv), self.cx.k.held())
    }

    fn at(&mut self, lv: &[Level], values: &[Val], t: Tm) -> Val {
        let lv = self.lenv(lv);
        let v = self.el.m.eval_with(Scope::empty(lv), values, t);
        self.amb(v)
    }

    pub fn family(
        &mut self,
        (d, sort): SortId,
        lv: &[Level],
        args: impl IntoIterator<Item = Val>,
    ) -> Val {
        let (lv, args) = (self.lenv(lv), Vec::from_iter(args));
        self.el.m.data_value(d, sort, lv, &args)
    }

    pub fn con_value(&mut self, c: ConId, lv: &[Level], ps: &[Val], fields: &[Val]) -> Val {
        if self.con_decl(c).dims == 0 {
            return self.el.m.con_value(c, fields);
        }
        let lv = self.levels(lv);
        let head = self.el.m.reference(Node::PathCon(c, lv));
        let head = self.el.eval(self.cx, head);
        self.el.m.apps(head, ps.iter().chain(fields).copied())
    }

    pub fn entry_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
        self.going()?;
        let k = earlier.len();
        let (lv, ps, entry) = match &tele.of {
            TeleOf::Record(ty) => {
                let ty = self.head(ty.val)?;
                return Ok(self.field_after(ty, earlier));
            }
            TeleOf::Fields { con, levels, ps } => (levels, &ps[..], self.con_info(*con).fields[k]),
            TeleOf::Indices { sort, levels, ps } => (
                levels,
                &ps[..],
                self.el.m.data(sort.0).sorts[sort.1 as usize].indices[k],
            ),
            TeleOf::Parameters { sort, levels } => {
                (levels, &[][..], self.el.m.data(sort.0).params[k])
            }
            TeleOf::Eqs {
                con,
                levels,
                ps,
                target_fields,
                scrutinee_fields,
            } => {
                let ap = self.congruence(*con)?;
                let lv = self.lenv(levels);
                let ty = self.el.m.def_type(ap, lv);
                let sides = ps.iter().chain(target_fields).chain(scrutinee_fields);
                let args = Vec::from_iter(sides.map(|v| v.val).chain(earlier.iter().copied()));
                let args = self.el.m.run_of(&args);
                return Ok(self.el.m.along(ty, args, true));
            }
        };
        Ok(self.at(lv, &[&vals(ps), earlier].concat(), entry))
    }

    pub fn rest_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
        let (k, TeleOf::Record(ty)) = (earlier.len(), &tele.of) else {
            unreachable!("asked of a record's fields")
        };
        if k + 1 == tele.len {
            return self.entry_of(tele, earlier);
        }
        let ty = self.head(ty.val)?;
        let (labels, fields) = (self.el.m.labels(ty), self.el.m.tele(ty, FIELDS));
        let labels = match self.kind(ty) == Some(Kind::RecTy) && labels == self.places(tele.len) {
            true => self.places(tele.len - k),
            false => {
                let rest = &self.el.m.terms.labels(labels)[k..];
                self.el.m.out().labels(rest)
            }
        };
        let rest = self.el.mk(Node::RecTy(labels, &fields[k..]));
        let at = self.el.m.record_fields(ty).expect("a record type").0;
        Ok(self.el.m.eval_with(at, earlier, rest))
    }

    pub fn target_of(&mut self, tele: &ConTele<K>, fields: &[Val]) -> Ask<Vec<Typed<V>>> {
        self.going()?;
        let TeleOf::Fields { con, levels, ps } = &tele.fields.of else {
            unreachable!("a constructor's fields")
        };
        let (ps, decl) = (vals(ps), self.con_decl(*con));
        let all = [&ps, fields].concat();
        let target = &self.con_info(*con).target;
        let each = |&e| {
            let (v, cube) = (
                self.at(levels, &all, e),
                self.el.m.terms.flags(e) & DIM != 0,
            );
            if cube {
                self.computed(v, &mut Map::default())
            } else {
                v
            }
        };
        let target = Vec::from_iter(target.iter().map(each));
        let indices =
            &self.el.m.data(self.el.m.con_ref(*con).data).sorts[decl.sort as usize].indices;
        let lv = self.lenv(levels);
        Ok(self.typed(lv, &ps, indices, &target))
    }

    /// With what the forms of the cube compute to, beneath constructors, records and calls.
    pub fn computed(&mut self, was: Val, done: &mut Map<Val, Val>) -> Val {
        if let Some(&known) = done.get(&was) {
            return known;
        }
        self.el.m.deeper();
        let v = self.el.m.to_call(was);
        let v = match self.kind(v) {
            Some(Kind::Con | Kind::Rec | Kind::Call | Kind::Rigid | Kind::Data) => {
                let parts = self.el.m.parts(v).iter().map(|it| self.computed(it, done));
                let parts = Vec::from_iter(parts);
                self.el.m.like(v, parts)
            }
            _ if let outer = self.el.m.outer(self.cx.k, self.base)
                && let named = self.el.m.as_its_let(outer, v)
                && named != v =>
            {
                named
            }
            // (a function or a path that a form computes to has no term without its type)
            _ if self.el.m.read(&Ren::own(self.cx.k), v).is_err() => was,
            _ => v,
        };
        done.insert(was, v);
        v
    }

    pub fn type_of_method(&mut self, c: ConId, head: &ElimHead<K>, earlier: &[T]) -> Ask<Val> {
        self.going()?;
        let (d, at) = (head.sort.0, self.el.m.con_ref(c).at as usize);
        let (data, motives) = (self.el.m.data(d), self.motives(head));
        self.evaluates |= self.facts(head.sort)?.paths_in_the_signature;
        let first = data.params.len() + data.sorts.len();
        let before = if data.cons[at].dims > 0 { at } else { 0 };
        let ty = self.el.shared_types(d)[first + at];
        let (mut values, free) = (vec![Val::STAR; first + before], self.el.free_in(ty));
        let all = values.len() as u32;
        let named = |k: usize| free.contains(&(all - 1 - k as u32));
        for (k, &t) in head.ps.iter().chain(&motives).enumerate() {
            if named(k) {
                values[k] = self.value_of(t);
            }
        }
        let mut earlier = earlier.iter();
        for k in 0..before {
            let method = match self.computes(head, data.cons[k].sort) {
                true => *earlier.next().expect("the earlier methods"),
                false => self.trivial_method(d, k),
            };
            if named(first + k) {
                values[first + k] = self.value_of(method);
            }
        }
        let levels = [&head.levels[..], &[head.motive_level]].concat();
        if data.cons[at].fields.len() <= MANY {
            return Ok(self.at(&levels, &values, ty));
        }
        let lv = self.lenv(&levels);
        let at = self.el.m.push_all(Scope::empty(lv), values);
        Ok(self.binder_by_binder(at, ty))
    }

    pub fn facts_by(&mut self, c: ConId) -> Ask<Rc<Declared<K>>> {
        let (d, _, con, _) = self.el.m.con_of(c);
        self.facts((d, con.sort))
    }

    fn congruence(&mut self, c: ConId) -> Ask<DefId> {
        let (con, sort) = (self.el.m.con_ref(c), self.con_decl(c).sort);
        let data = self.el.m.outer_id(con.data.0).1;
        let row = self.el.looks.derived(antt_tree::ids::Sort { data, sort });
        match row.and_then(|row| row.ap.iter().find(|it| it.0 == con.at)) {
            Some(it) => Ok(self.el.m.def_id(it.1)),
            None => self.stop(antt_matches::stop::Stopped::rests_on(
