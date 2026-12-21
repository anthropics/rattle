



















                            (self.el.m.app(v, Val::STAR), self.el.m.pi_cod(ty, Val::STAR));
                            return Ok(found);
                        (ConId(self.el.m.aux(v)), self.el.m.path_parts(v));
                        con,
                        fields.iter().chain(dims.iter()).map(V::from).collect(),
                        if let found @ Some(_) = self.first_part(v, ty)? {
                        let (v, ty) =
                        let [v, ty] = [v, ty].map(|it| self.el.m.subst(it, s));
                        let params = &m.record(r).params;
                        return Ok(found);
                        Some((r, self.typed(lv, &[], params, &ps.to_vec())))
                        ty,
                        ty: dom.into(),
                        value: arg.into(),
                        }
                    (part, self.el.m.params(part).len())
                    ))
                    .el
                    .m
                    .m
                    .run_of(&Vec::from_iter(dims.iter().map(|i| i.1.val)));
                    .vproj(p(self, 0), p(self, 1), p(self, 2), p(self, 3), v),
                    _ => Dom::Term(dom.into()),
                    _ => None,
                    along_the_spine.push(Typed {
                    declared,
                    fields,
                    for s in self.el.m.clauses(self.el.m.part(dom, 0)) {
                    if let found @ Some(_) = self.first_part(field, its)? {
                    indices: self.typed(lv, ps, tele, indices),
                    let (con, (_, fields, dims)) =
                    let (con, fields) = self.el.m.as_con(v).expect("a constructor");
                    let (field, its) = (self.el.m.proj(v, label), self.el.m.field_type(ty, v, k));
                    let fields = self.fields_at(con, ty, &fields.to_vec());
                    let part = self.el.m.elim_part(self.el.m.part(frame, 1), None);
                    levels: m.terms.levels(lv.levels()).to_vec(),
                    Ok(self.path_con_head(
                    Ok(ValueHead::Con { con, fields })
                    p(self, 3),
                    part
                    ps: self.typed(lv, &[], params, ps),
                    return Ok(None);
                    return Ok(None);
                    self.el.m.cap(p(self, 0), p(self, 1), p(self, 3), tubes, v),
                    sort: (d, sort),
                    tele,
                    var(m, outer + rec.doms + at)
                    View::CofSort => Dom::Cofibration(dom.into()),
                    View::Interval => Dom::Dimension,
                    View::ProofSort(face) => Dom::Proof(dom.into(), face),
                    View::Record(r, lv, ps) => {
                    }
                    }
                    }
                    });
                (
                (self.el.m.app(v, x), self.el.m.pi_cod(ty, x))
                (self.el.m.ext_app(v, dims, ty), self.el.m.family(ty, dims))
                )
                .and_then(|is| Ok(is && self.converts(Some(ty), v, candidate)?));
                .count() as u32;
                .el
                .later_with(Scope::empty(lv), &all[..before.len() + k], ty);
                .m
                .rev()
                .take_while(|&k| passed[k as usize] == k)
                _ => (frame, 0),
                _ => {
                _ if v.neutral() || v.tag() == Tag::Obj => Ok(ValueHead::Other),
                all.push(if at == 0 {
                asked = waits;
                break;
                continue;
                dims: dims as usize,
                for (k, &label) in labels.iter().enumerate() {
                frames.push(v);
                if !binder && k >= skip {
                if self.el.m.on_a_face(ty, dims).is_some() {
                if self.kind(dom) == Some(Kind::ProofSort) {
                Kind::Elim => {
                Kind::Pi
                Kind::Proj => continue,
                let (of, len) = (TeleOf::Record(ty.into()), fields.len());
                let (params, tele, all) = (&m.data(d).params, m.tele(ty, INDICES), all.to_vec());
                let (ps, indices) = all.split_at(params.len());
                let at = passed.iter().position(|&it| it == k).expect("each once") as u32;
                let binder = matches!(dom, Val::INTERVAL | Val::COF_SORT) || arg == Val::STAR;
                let declared = match view {
                let dims = self
                let dims = self.fresh_dims(&vec![Hint::Nothing; self.el.m.binds(ty)]);
                let dom = m.pi_dom(ty);
                let dom = match m.view(dom) {
                let dom = self.el.m.pi_dom(ty);
                let dom = self.el.m.pi_dom(ty);
                let fields = m.terms.labels(m.labels(ty)).to_vec();
                let labels = self.el.m.terms.labels(self.el.m.labels(ty));
                let tele = Tele { of, len };
                let tubes = self.el.m.parts(ty).from(4);
                let x = self.binder(dom, Hint::Nothing).1.val;
                m.body_text(terms.def(holder)?.0, lv.held())?,
                None
                None => return Ok(None),
                None => return ty,
                None if ty.tag() == Tag::Call => ty = self.el.m.step(ty),
                p(self, 2),
                return Ok(None);
                return Ok(Some(it));
                self.el
                Some(Kind::PathCon) => {
                Some(next) => ty = next,
                ty = self.el.m.pi_cod(ty, arg);
                ty = self.head(ty)?;
                ty: ty.into(),
                TypeHead::Data {
                TypeHead::Pi { dom, cod: ty }
                TypeHead::Record {
                u32::from(star),
                value: value.into(),
                var(m, outer),
                Vec::from_iter((0..rec.doms).map(|k| var(m, outer + 1 + k))),
                x => x,
                | Kind::Ext
                | Kind::HComType,
                | Kind::Record
                | Kind::RecTy
                | Kind::Sub
                | Kind::V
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
                };
                };
            && !m.reads_empty_types
            && let Node::Pi(dom, _) = self.el.m.node(t)
            && m.open_in(a).max(m.open_in(b)) == Open::Terms
            (body, proofs) = (
            ) => Ok(self.up_to_eta(v, ty)?.map_or(ValueHead::Other, found)),
            ),
            );
            );
            .all(|r| r.val.atom().is_some_and(|x| self.own_at(x).is_some()))
            .chain(std::iter::repeat(Val::INTERVAL.into()));
            .collect();
            .entry_type(ty, FIELDS, earlier.len(), |_, k| earlier[k])
            .filter(|_| v.tag() == Tag::Var)?;
            .iter()
            .iter()
            .iter()
            .m
            .map(|(&value, ty)| Typed { value, ty })
            .map(|it| it.ty)
            .own_at(self.el.m.aux(v))
            .then_some(())?;
            .zip(types)
            // λ w̄ b̄′. f ā b̄, with the field at w̄ for x; under ā and the field; less the λs that η takes away
            _ => Ok(ValueHead::Other),
            _ => return Ok(None),
            _ => return self.head(v).map(Some),
            _ => TypeHead::Stuck,
            along_the_spine,
            Asked::No => Ok(false),
            Asked::Waits(on) => self.waits(on),
            Asked::Yes => Ok(true),
            at_the_head,
            false => ValueHead::Component { of: x, path },
            for (k, arg) in args.iter().enumerate() {
            for k in 0..inner - kept {
            frames.push(spine);
            frames.push(v);
            given.push(field);
            given.push(m.eval_with(at, &[before, &[field]].concat(), call));
            if is? {
            if let waits @ Asked::Waits(_) = self.el.ask(self.cx, ty, a, b) {
            j.converts(Some(ty), x, y)
            Lenv::of(self.el.m.part(ty, 0)),
            let (applied, skip) = match self.el.m.kind(frame) {
            let (mut ty, args) = self.el.m.function(applied);
            let (r, ws) = (
            let (takes, head) = (inner - 1 - kept, m.reference(Node::Def(d, lv.levels())));
            let [x, y] = [(); 2].map(|()| j.binder(ty, Hint::Nothing).1.val);
            let at = Scope::empty(Lenv::new(Levels::NONE, lv.held()));
            let call = m.out().app(head, &all);
            let call = m.out().lams(rec.doms + takes, call);
            let candidate = (it.1.iter()).fold(self.bound(it.0).val, |v, &f| self.el.m.proj(v, f));
            let depth = outer + 1 + rec.doms + takes;
            let dom = Dom::Term(self.amb(dom).into());
            let dom = self.el.m.eval_in(at, dom);
            let is = (self.converts(None, its, ty))
            let its = self.el.m.type_of(candidate);
            let kept = (1..inner)
            let mut all = Vec::from_iter((0..outer).map(|k| var(m, k)));
            let outer = std::mem::replace(&mut self.el.m.reads_empty_types, true);
            let part = m.out().app(r, &ws);
            let Some(it) = self.as_a_component(candidate) else {
            let Some(rec) = rec else {
            let ty = self
            let var = |m: &mut Machine, level: u32| m.out().var(depth - 1 - level);
            m.reads_empty_types = true;
            match self.by_its_clause(ty) {
            None => Ok(v),
            path.push(Name(self.el.m.aux(v)));
            projections_only,
            return None;
            return None;
            return None;
            return Ok(found(it));
            return Ok(None);
            return Ok(None);
            return Ok(self.own_at(x).map_or(ValueHead::Other, ValueHead::Variable));
            return Ok(true);
            return Ok(TypeHead::Pi { dom, cod: ty });
            return Ok(written);
            return ValueHead::Other;
            self.el.m.params(ty).to_vec(),
            self.el.m.reads_empty_types = false;
            self.el.m.reads_empty_types = outer;
            self.going()?;
            Some(
            Some(b) => self.waits(On::Blank(b)),
            Some(Kind::Data) => match self.kind(v) {
            Some(Kind::Ext) => {
            Some(Kind::HComType) => {
            Some(Kind::Pi) => {
            Some(Kind::Record | Kind::RecTy) => {
            Some(Kind::Rigid) if self.is_an_axiom(DefId(self.el.m.aux(v))) => {
            Some(Kind::Sub) => (self.el.m.out_s(v), p(self, 0)),
            Some(Kind::Sub) if p(self, 1) == Val::TOP => return Ok(None),
            Some(Kind::V) => (
            Some(Kind::Var) => match self.own_at(self.el.m.aux(v)) {
            spine = self.el.m.part(spine, 0);
            true => ValueHead::Variable(x),
            ty = self.amb(ty);
            ty = self.el.m.to_call(ty);
            Typed {
            v = self.el.m.part(v, 0);
            v = self.el.m.part(v, 0);
            view @ (View::Record(..) | View::RecTy(..)) => {
            View::Data(d, sort, lv, all) => {
            View::Ext(dims, ..) => TypeHead::Ext {
            View::Interval | View::CofSort | View::ProofSort(_) => TypeHead::Former,
            View::Pi(..) => {
            View::Sub(..) => TypeHead::Subtype,
            View::Type(_) => TypeHead::Universe,
            |j: &Self, f: Val| j.el.m.kind(f) == Kind::Proj || f == v && j.el.m.parts(v).len() == 1;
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
            },
            },
            },
            };
            };
            };
        &mut self,
        (data.sorts.len() == 1 && data.cons.iter().all(|c| c.dims == 0)).then_some(())?;
        (terms.var(e) == Some(inner) && each_once && args.len() == (outer + inner) as usize)
        );
        // (a blank at an empty type is given no element, so it is waited for)
        // (a sealed function's body is its holder at the proof)
        before: &[Val],
        for (field, rec) in fields.iter().zip(&info.recs) {
        for candidate in frames.into_iter().rev() {
        for frame in frames.into_iter().rev().filter(|_| parts) {
        frames.push(spine);
        given.extend(passed[1..].iter().map(|&k| rest[k as usize]));
        if !dims
        if a == b {
        if asked == Asked::Yes
        if let Some((at, t)) = self.rest_of_a_method(ty)
        if let Some((holder, star)) = referent(terms, body).filter(|_| m.is_sealed(d)) {
        if let Some(it) = self.as_a_component(v) {
        if let Some(written) = self.as_written(value, v, ty) {
        if let View::CofVar(x) = self.el.m.view(v) {
        if spine.tag() != Tag::Var || self.el.m.aux(spine) >= depth {
        let ((_, 0, shared), (inner, body)) = (terms.cases(cases)?, terms.lams(body)) else {
        let (_, data, _, info) = m.con_of(c);
        let (before, rest) = args.split_at(outer as usize);
        let (c, fields) = m.as_con(on)?;
        let (e, passed) = terms.app(body)?;
        let (fields, dims) = all.split_at(self.con_decl(con).fields.len());
        let (lv, ps) = (
        let (mut v, mut frames) = (self.head(v)?, Vec::new());
        let (outer, body) = terms.lams(body);
        let (passed, args) = (passed.collect::<Option<Vec<_>>>()?, args.to_vec());
        let (terms, mut body, mut proofs) = (m.terms, m.body_text(d, lv.held())?, 0);
        let (ty, a, b) = (ty.map(|ty| self.amb(ty)), self.amb(a), self.amb(b));
        let (v, ty) = (self.head(value.val)?, self.head(ty.val)?);
        let (v, ty) = match self.kind(ty) {
        let all = [before, values].concat();
        let at_the_head = match self.kind(v) {
        let bare =
        let depth = self.cx.depth();
        let each = |(k, (&ty, &value)): (usize, (&Tm, &Val))| {
        let each_once = passed.len() == inner as usize && (0..inner).all(|k| passed.contains(&k));
        let fields = all
        let found = |(x, path): (X, Vec<Name>)| match path.is_empty() {
        let labels = self.el.m.labels(ty);
        let m = &mut *self.el.m;
        let m = &mut *self.el.m;
        let m = &mut *self.el.m;
        let method = m.eval_with(Scope::empty(lv), before, method);
        let method = shared[data.params.len() + 1 + m.con_ref(c).at as usize];
        let mut along_the_spine = Vec::new();
        let mut asked = self.el.ask(self.cx, ty, a, b);
        let mut frames = Vec::new();
        let mut given = Vec::new();
        let mut path = Vec::new();
        let Node::Let(_, cases, body) = terms.node(body) else {
        let on = m.force(rest[passed[0] as usize]);
        let one = self.scope(|j| {
        let outer = outer.checked_sub(proofs)?;
        let outer = std::mem::replace(&mut self.el.m.reads_empty_types, true);
        let p = |j: &Self, k| j.el.m.part(ty, k);
        let passed = passed.iter().map(|&x| inner.checked_sub(1 + terms.var(x)?));
        let projections_only = frames.iter().all(|&f| bare(self, f));
        let Some(mut spine) = self.scope(|j| j.first_part(v, ty))? else {
        let tele = self.el.m.tele(ty, self.el.m.con_ref(con).at);
        let ty = self.amb(ty);
        let ty = self.by_its_clauses(ty);
        let ty = self.el.m.former(ty);
        let ty = self.head(ty)?;
        let ty = self.head(ty)?;
        let typed = self.fields_at(con, ty, &super::vals(fields));
        let types = typed
        let v = self.amb(v);
        let v = self.el.m.former(v);
        let View::Call(d, lv, args) = m.view(call) else {
        let x = self
        loop {
        lv: Lenv,
        match asked {
        match self.el.m.blocker(v) {
        match self.kind(ty) {
        Ok(match m.view(ty) {
        Ok(None)
        Ok(Some(Neutral {
        one
        path.reverse();
        self.answer(asked)
        self.el
        self.el.looks.is_an_axiom(self.el.m.outer_id(d.0).1)
        self.el.m.meter.probe();
        self.el.m.mk(Kind::Rec, labels.0, fields.iter().copied())
        self.el.m.reads_empty_types = outer;
        self.first_part(v, ty)
        self.going()?;
        self.going()?;
        self.typed(lv, &ps, tele, fields)
        Some((x, path))
        Some(m.apps(method, given))
        tele.iter().zip(values).enumerate().map(each).collect()
        tele: &[Tm],
        ValueHead::PathCon { con, fields }
        values: &[Val],
        while self.kind(v)? == Kind::Proj {
        while spine.stuck() && self.kind(spine).is_some_and(|kind| kind.tag() == Tag::Flex) {
        while v.stuck() && matches!(self.kind(v), Some(Kind::App | Kind::Proj | Kind::Elim)) {
        {
        {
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
        }
        })
        }))
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Vec<Typed<V>> {
    /// A call of `λ ā. let e = elim X P m̄ in λ b̄. e x b̄′` at a constructor is its case, with calls for the hypotheses (matches 2.2).
    /// A path constructor is a head only at dimensions of the match's own.
    /// A variable of the match, or a path of projections on one, as it stands.
    /// The head form, which is not stuck on a blank.
    /// The type of the record's field number `earlier.len()`.
    /// The value as a neutral (matches 2.3b). `parts`: with the parts of its spine.
    /// The variable or component that `v` is by η. It heads what `v` comes to at the first part of the type that has no η.
    /// Values along a telescope that stands under `before`, each with its type.
    ConId, DefId, Kind, Lenv, Levels, Machine, Name, Node, Open, Scope, Tag, Tm, Val, View,
    fn as_a_component(&self, mut v: Val) -> Option<(X, Vec<Name>)> {
    fn by_its_clause(&mut self, call: Val) -> Option<Val> {
    fn by_its_clauses(&mut self, mut ty: Val) -> Val {
    fn first_part(&mut self, v: Val, ty: Val) -> Ask<Option<Val>> {
    fn is_an_axiom(&mut self, d: DefId) -> bool {
    fn path_con_head(&mut self, con: ConId, ty: Val, all: Vec<V>) -> ValueHead<K> {
    fn up_to_eta(&mut self, v: Val, ty: Val) -> Ask<Option<(X, Vec<Name>)>> {
    pub fn answer(&mut self, asked: Asked) -> Ask<bool> {
    pub fn converts(&mut self, ty: Option<Val>, a: Val, b: Val) -> Ask<bool> {
    pub fn field_after(&mut self, ty: Val, earlier: &[Val]) -> Val {
    pub fn fields_at(&mut self, con: ConId, ty: Val, fields: &[Val]) -> Vec<Typed<V>> {
    pub fn head(&mut self, v: Val) -> Ask<Val> {
    pub fn neutral(&mut self, v: Val, parts: bool) -> Ask<Option<Neutral<K>>> {
    pub fn one_element(&mut self, ty: Val) -> Ask<bool> {
    pub fn record_value(&mut self, ty: Val, fields: &[Val]) -> Val {
    pub fn type_head(&mut self, ty: Val) -> Ask<TypeHead<K>> {
    pub fn typed(
    pub fn value_head(&mut self, Typed { value, ty }: Typed<V>) -> Ask<ValueHead<K>> {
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
//! The judgments (matches 2, 19.2). None solves a blank.
impl Judge<'_, '_, '_> {
use antt_matches::sem::*;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::shape::referent;
use antt_values::{
use crate::unify::Asked;
use crate::wait::On;
use super::{Judge, K, V, X};
}
};
