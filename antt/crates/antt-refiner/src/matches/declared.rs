




















                        names: names(self, e.value.val),
                        self.el.m.field_type(ty, v, k).into(),
                        self.el.m.proj(e.value.val, label).into(),
                    (self.el.m.terms.labels(self.el.m.labels(ty)), Vec::new());
                    );
                    *method = m.substitute(*method, &|m, x| m.out().var(x - k));
                    .into_iter()
                    .map(|e| self.target_place(e, fields, full));
                    binders: it.doms as usize,
                    FieldSet::of(free.filter_map(|x| k.checked_sub(1 + x as usize)))
                    let (value, ty) = (
                    let free = self.el.free_in(info.fields[k]).into_iter();
                    member: it.sort as usize,
                    nth: nth.next().expect("a number"),
                    parts.push((label, self.target_place(Typed { value, ty }, fields, full)?));
                    return Ok(Place::Other {
                    });
                && let named = self.el.m.as_its_let(outer, v)
                && named != v =>
                && terms.level_constant(data.universe) == 0,
                &ps[..],
                (con.data, sort),
                (levels, &[][..], self.el.m.data(sort.0).params[k])
                .any(Option::is_some)
                .collect()
                .collect(),
                .el
                .into_iter()
                .iter()
                .looks
                .map(|&t| Tm(t as u32))
                .map(|e| j.target_place(e, fields, full))
                .row(f)
                .row_of(Kernel::Con(antt_tree::ids::Con { data: wire, con: k }));
                .skip(before)
                .telescope
                _ => Open::Open,
                _ => Open::Open,
                _ => unreachable!("an eliminator's type"),
                _ if bare => closed(ClosedBy::Host),
                _ if bare => closed(ClosedBy::Host),
                _ if data.sorts.iter().any(|s| !s.indices.is_empty()) => closed(ClosedBy::Index),
                _ if paths && data.sorts.len() > 1 => closed(ClosedBy::Mutual),
                _ if paths => closed(ClosedBy::PathConstructor),
                _ if paths => closed(ClosedBy::PathConstructor),
                all.push(j.binder(ty, Hint::Nothing).1.val);
                con,
                con,
                Derived::Ap(c),
                dims: decl.dims as usize,
                faces: self.face_kinds(con),
                false => self.trivial_method(d, k),
                fields: (0..decl.fields.len()).map(each).collect(),
                for (k, &label) in labels.iter().enumerate() {
                if con.dims == 0 {
                if v.tag() != Tag::Rec {
                implicit: row.is_some_and(|it| it.get(k).is_some_and(Option::is_some)),
                let (labels, mut parts) =
                let ap = self.congruence(*con)?;
                let args = self.el.m.run_of(&args);
                let args = Vec::from_iter(sides.map(|v| v.val).chain(earlier.iter().copied()));
                let lv = self.lenv(levels);
                let parts = parts
                let parts = self.el.m.parts(v).iter().map(|it| self.computed(it, done));
                let parts = Vec::from_iter(parts);
                let rest = &self.el.m.terms.labels(labels)[k..];
                let sides = ps.iter().chain(target_fields).chain(scrutinee_fields);
                let ty = j.el.m.eval_with(at, &all, ty);
                let ty = self.el.m.def_type(ap, lv);
                let ty = self.head(ty.val)?;
                let v = self.head(e.value.val)?;
                levels,
                levels,
                named
                names: FieldSet::none(),
                names: {
                Node::Pi(dom, cod) => (dom, ty = cod).0,
                Place::Con(con, parts.collect::<Ask<_>>()?)
                Place::Field(k, path)
                Place::Record(parts.into())
                ps,
                recursive: info.recs[k].as_ref().map(|it| Recursive {
                return Ok(self.el.m.along(ty, args, true));
                return Ok(self.field_after(ty, earlier));
                Scope::empty(Lenv::new(Levels::NONE, j.cx.k.held())),
                scrutinee_fields,
                self.at(levels, &all, e),
                self.computed(v, &mut Map::default())
                self.el.m.data(sort.0).sorts[sort.1 as usize].indices[k],
                self.el.m.like(v, parts)
                self.el.m.out().labels(rest)
                self.el.m.terms.flags(e) & DIM != 0,
                target: self.places_of(con, false)?,
                target_fields,
                terms.mentions(indices[k], (k - 1 - j) as u32, (k - j) as u32)
                true => *earlier.next().expect("the earlier methods"),
                v
                values[first + k] = self.value_of(method);
                values[k] = self.value_of(t);
                Vec::new(),
                }
                }
                }
                }),
                },
            &self.el.m.data(self.el.m.con_ref(*con).data).sorts[decl.sort as usize].indices;
            (computed.way, computed.calls) = (Way::Normal, false);
            )),
            ),
            );
            );
            // (a function or a path that a form computes to has no term without its type)
            [from, m.of_items.words.len()].map(|n| n as u64)
            _ => MayWrite::APattern,
            _ => v,
            _ => {
            _ if let outer = self.el.m.outer(self.cx.k, self.base)
            _ if looks.field(wire, k as u32).is_some_and(implicit) => MayWrite::ABlank,
            _ if looks.field_is_hidden(wire, k as u32) => MayWrite::Nothing,
            _ if self.el.m.read(&Ren::own(self.cx.k), v).is_err() => was,
            all
            below: match () {
            computed.stamp = j.el.m.stamp();
            cons,
            cons.push(ConDecl {
            false => {
            FieldSet::of((0..n).filter(named).map(|k| k as usize))
            for &ty in data.params.iter().chain(&info.fields) {
            for ((method, con), k) in all[first..].iter_mut().zip(&data.cons).zip(0..) {
            if cube {
            if named(first + k) {
            if named(k) {
            in_type_zero: terms.level_scope(data.universe) == 0
            indices: indices.len(),
            let (at, mut all) = (
            let (data, mut ty) = (m.data(d), m.elim_type(d, 0));
            let (info, mut nth) = (self.con_info(con), 0..);
            let (mut computed, n) = (Ren::own(j.cx.k), fields.len() as u32);
            let (ps, fields) = all.split_at(data.params.len());
            let (v, cube) = (
            let all = Vec::from_iter(find(m).into_iter().map(|t| u64::from(m.keep_term(t).0)));
            let con = ConId(data.first_con.0 + k);
            let each = |_| match m.terms.node(ty) {
            let each = |k: usize| FieldDecl {
            let first = data.params.len() + data.sorts.len();
            let from = m.of_items.words.len();
            let indices = &data.sorts[j.con_decl(c).sort as usize].indices;
            let method = match self.computes(head, data.cons[k].sort) {
            let mut all = Vec::from_iter((0..first + data.cons.len()).map(each));
            let named = |&k: &u32| t.is_none_or(|t| j.el.m.terms.mentions(t, n - 1 - k, n - k));
            let row = row.map(|it| &self.el.looks.row(it).telescope);
            let row = self
            let t = j.el.m.read(&computed, v).ok();
            let target = j.typed(at.lv, ps, indices, &target);
            let target = Vec::from_iter(info.target.iter().map(|&e| j.el.m.eval_with(at, &all, e)));
            looks
            m.of_items.words.extend(all);
            no_confusion: match () {
            None => find(self.m).into(),
            None => self.stop(antt_matches::stop::Stopped::rests_on(
            path_constructors: cons.iter().any(|c| c.dims > 0),
            paths_in_the_signature: paths,
            rests_on: rests_on(indices.len(), |k, j| {
            return known.clone();
            return known;
            return Ok(known.clone());
            return Ok(Place::Other {
            return Ok(self.at(&levels, &values, ty));
            return Ok(Vec::new());
            return self.el.m.con_value(c, fields);
            return self.entry_of(tele, earlier);
            self.kind(ty),
            self.value_head(e)?
            signature: (0..data.sorts.len() as u32).map(|k| (s.0, k)).collect(),
            Some([from, to]) => (self.m.of_items.words[from as usize..to as usize].iter())
            Some(it) => Ok(self.el.m.def_id(it.1)),
            Some(Kind::Con | Kind::Rec | Kind::Call | Kind::Rigid | Kind::Data) => {
            Some(Kind::Pi | Kind::Record | Kind::RecTy | Kind::Ext | Kind::Sub)
            target
            TeleOf::Eqs {
            TeleOf::Fields { con, levels, ps } => (levels, &ps[..], self.con_info(*con).fields[k]),
            TeleOf::Indices { sort, levels, ps } => (
            TeleOf::Parameters { sort, levels } => {
            TeleOf::Record(ty) => {
            true => self.places(tele.len - k),
            unreachable!("a constructor's fields")
            unreachable!("asked of a record's fields")
            ValueHead::Component { of, path } if let Some(k) = field(self, of) => {
            ValueHead::Con { con, fields: parts } => {
            ValueHead::Other
            ValueHead::Variable(x) if let Some(k) = field(self, x) => Place::Field(k, Vec::new()),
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
            } => {
            } else {
            }),
            });
            });
            },
            },
            };
            };
            };
        &mut self,
        (d, sort): SortId,
        ) && self.one_element(ty)?;
        // (in the value with its definitions folded and all else computed)
        all
        args: impl IntoIterator<Item = Val>,
        done.insert(was, v);
        for (decl, k) in data.cons.iter().zip(0..).filter(|it| it.0.sort == s.1) {
        for (k, &t) in head.ps.iter().chain(&motives).enumerate() {
        for k in 0..before {
        if !full && self.el.m.reach(e.value.val, &mut self.el.matches.reach) <= first {
        if data.cons[at].fields.len() <= MANY {
        if info.target.is_empty() {
        if k + 1 == tele.len {
        if let Some(&known) = done.get(&was) {
        if let Some(known) = self.el.matches.declared.get(&key) {
        if let Some(known) = self.matches.shared.get(&d) {
        if self.con_decl(c).dims == 0 {
        Lenv::new(self.levels(lv), self.cx.k.held())
        let (con, sort) = (self.el.m.con_ref(c), self.con_decl(c).sort);
        let (d, _, con, _) = self.el.m.con_of(c);
        let (d, at) = (head.sort.0, self.el.m.con_ref(c).at as usize);
        let (data, info) = (self.el.m.data(self.el.m.con_ref(c).data), self.con_info(c));
        let (data, motives) = (self.el.m.data(d), self.motives(head));
        let (data, terms) = (self.el.m.data(s.0), self.el.m.terms);
        let (k, TeleOf::Record(ty)) = (earlier.len(), &tele.of) else {
        let (labels, fields) = (self.el.m.labels(ty), self.el.m.tele(ty, FIELDS));
        let (looks, sort) = (self.el.looks, s.1);
        let (looks, wire) = (self.el.looks, self.el.m.outer_id(r.0).1);
        let (lv, args) = (self.lenv(lv), Vec::from_iter(args));
        let (lv, ps, entry) = match &tele.of {
        let (mut values, free) = (vec![Val::STAR; first + before], self.el.free_in(ty));
        let (ps, decl) = (vals(ps), self.con_decl(*con));
        let all = [&ps, fields].concat();
        let all = values.len() as u32;
        let all: Rc<[Tm]> = match of_item(self.m, |m| m, (SHARED, DefId(d.0), Held::NONE), keep) {
        let at = self.el.m.push_all(Scope::empty(lv), values);
        let at = self.el.m.record_fields(ty).expect("a record type").0;
        let bare = row.is_some_and(|it| it.rec.is_none());
        let before = if data.cons[at].dims > 0 { at } else { 0 };
        let before = self.el.m.record(r).params.len() + 1;
        let closed = |by| Open::ClosedByShape(by);
        let data = self.el.m.outer_id(con.data.0).1;
        let each = |&e| {
        let field = |j: &Self, x| j.bound(x).level.checked_sub(first).map(|k| k as usize);
        let find = |m: &mut Machine| {
        let first = data.params.len() + data.sorts.len();
        let first = self.cx.depth() - fields.len() as u32;
        let head = if one && self.head(e.value.val)?.tag() != Tag::Var {
        let head = self.el.eval(self.cx, head);
        let head = self.el.m.reference(Node::PathCon(c, lv));
        let implicit = |f| {
        let indices =
        let indices = &data.sorts[s.1 as usize].indices;
        let k = earlier.len();
        let keep = |m: &mut Machine, _| {
        let key = (s, self.cx.k.held());
        let labels = match self.kind(ty) == Some(Kind::RecTy) && labels == self.places(tele.len) {
        let levels = [&head.levels[..], &[head.motive_level]].concat();
        let lv = self.lenv(&levels);
        let lv = self.lenv(levels);
        let lv = self.lenv(lv);
        let lv = self.levels(lv);
        let made = Rc::new(Declared {
        let mut cons = Vec::new();
        let mut earlier = earlier.iter();
        let named = |k: usize| free.contains(&(all - 1 - k as u32));
        let names = |j: &mut Self, v: Val| {
        let one = matches!(
        let paths = data.cons.iter().any(|c| c.dims > 0);
        let rest = self.el.mk(Node::RecTy(labels, &fields[k..]));
        let row = looks.derived(antt_tree::ids::Sort { data: wire, sort });
        let row = self.el.looks.derived(antt_tree::ids::Sort { data, sort });
        let target = &self.con_info(*con).target;
        let target = Vec::from_iter(target.iter().map(each));
        let TeleOf::Fields { con, levels, ps } = &tele.fields.of else {
        let ty = self.el.shared_types(d)[first + at];
        let ty = self.head(e.ty.val)?;
        let ty = self.head(ty.val)?;
        let v = match self.kind(v) {
        let v = self.el.m.eval_with(Scope::empty(lv), values, t);
        let v = self.el.m.to_call(was);
        let wire = self.el.m.outer_id(s.0.0).1;
        lv: &[Level],
        match () {
        match row.and_then(|row| row.ap.iter().find(|it| it.0 == con.at)) {
        Ok(made)
        Ok(match head {
        Ok(self.at(lv, &[&vals(ps), earlier].concat(), entry))
        Ok(self.binder_by_binder(at, ty))
        Ok(self.el.m.eval_with(at, earlier, rest))
        Ok(self.typed(lv, &ps, indices, &target))
        self.amb(v)
        self.el.m.apps(head, ps.iter().chain(fields).copied())
        self.el.m.con_of(c).2
        self.el.m.con_of(c).3
        self.el.m.data_value(d, sort, lv, &args)
        self.el.m.deeper();
        self.el.m.meter.probe();
        self.el.matches.declared.insert(key, made.clone());
        self.evaluates |= self.facts(head.sort)?.paths_in_the_signature;
        self.facts((d, con.sort))
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.holds(4 * size_of::<Place<K>>());
        self.matches.shared.insert(d, all.clone());
        self.scope(|j| {
        self.takes_steps(A_PLACE);
        v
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
        })
        })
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
        };
    ) -> Val {
    /// Only a path constructor's method stands under the methods before it.
    /// The types of what all eliminators of the declaration take first.
    /// What a declaration's texts are read under.
    /// What the target's places hold at generic parameters and fields (matches 3.6). `full`: also where no field is named.
    /// With what the forms of the cube compute to, beneath constructors, records and calls.
    ConId, DataId, DefId, Held, Kind, Lenv, Level, Levels, Machine, Node, RecId, Ren, Scope, Tag,
    fn at(&mut self, lv: &[Level], values: &[Val], t: Tm) -> Val {
    fn con_info(&mut self, c: ConId) -> &'h ConInfo {
    fn congruence(&mut self, c: ConId) -> Ask<DefId> {
    fn target_place(&mut self, e: Typed<V>, fields: &[Val], full: bool) -> Ask<Place<K>> {
    pub fn computed(&mut self, was: Val, done: &mut Map<Val, Val>) -> Val {
    pub fn con_decl(&mut self, c: ConId) -> &'h globals::Con {
    pub fn con_value(&mut self, c: ConId, lv: &[Level], ps: &[Val], fields: &[Val]) -> Val {
    pub fn entry_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
    pub fn facts(&mut self, s: SortId) -> Ask<Rc<Declared<K>>> {
    pub fn facts_by(&mut self, c: ConId) -> Ask<Rc<Declared<K>>> {
    pub fn family(
    pub fn lenv(&mut self, lv: &[Level]) -> Lenv {
    pub fn may_be_written(&mut self, r: RecId, k: usize) -> MayWrite {
    pub fn places_of(&mut self, c: ConId, full: bool) -> Ask<Vec<Place<K>>> {
    pub fn rest_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
    pub fn shared_types(&mut self, d: DataId) -> Rc<[Tm]> {
    pub fn target_of(&mut self, tele: &ConTele<K>, fields: &[Val]) -> Ask<Vec<Typed<V>>> {
    pub fn type_of_method(&mut self, c: ConId, head: &ElimHead<K>, earlier: &[T]) -> Ask<Val> {
    Tm, Val, globals,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Declarations: what may be read of them (matches 2.8, 19.5), and their telescopes at values (matches 19.4).
/// From so many fields on a method's type is read binder by binder.
/// The work of reading one place of a target, which is a tree where the value is a graph.
const A_PLACE: usize = 64;
const MANY: usize = 64;
impl El<'_, '_> {
impl<'h> Judge<'_, '_, 'h> {
use antt_matches::sem::*;
use antt_tree::rows::Kernel;
use antt_values::cube::FIELDS;
use antt_values::data::ConInfo;
use antt_values::hash::Map;
use antt_values::kept::{SHARED, of_item};
use antt_values::read::Way;
use antt_values::term::DIM;
use antt_values::{
use crate::El;
use std::rc::Rc;
use super::{Judge, K, SortId, T, V, vals};
}
}
};
