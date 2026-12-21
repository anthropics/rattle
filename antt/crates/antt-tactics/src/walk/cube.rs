




























                    _ => Ty::Unknown,
                    let (cx, v, ty) = under(tc, cx, it);
                    let ty = tc.m.subst(ty, it.s);
                    None => Ok(None),
                    Some(_) => Err(not_yet(tc, "VprojOrCap")),
                    Ty::Of(tc.m.pi_cod(ty, Val::STAR))
                    View::Sub(a, ..) => Ty::Of(a),
                    w.keep_place(tc, cx, v, ty)
                ..p.part(k, v, Ty::known(ty))
                _ => Ty::Unknown,
                break;
                let (cx, v, ty) = under(tc, cx, it);
                let here = p.part(first + it.number as usize, v, ty).within(cx);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                let new = self.part(tc, Step::Word("under in_s"), &p.part(0, x, of))?;
                let new = self.part(tc, Step::Word("under out_s"), &here)?;
                let of = match tc.m.view(ty) {
                let on = tc.m.part(v, 0);
                let on = tc.m.part(v, 0);
                let ty = Self::former(tc, p);
                match self.part(tc, Step::Word("under a stuck vproj or cap"), &here)? {
                Ok(new.map(|t| tc.mk(Node::InS(t))))
                Ok(new.map(|t| tc.mk(Node::OutS(t))))
                Ok(None)
                role,
                self.skips(tc, p.cx);
                self.under(tc, (cx, it.s), |w, tc, cx| {
                Ty::Of(ty)
                Ty::Type
                View::Pi(..) => {
                w.part(tc, step(it.number), &here)
                }
                }
                })
                };
            && (by.number < it.number || !tc.m.lies_within(by.s, it.s))
            && tc.m.lies_within(it.s, by.s)
            (cx, applied(tc, f, it.s), of)
            (cx, tc.m.app(line, i), of(kind, tc.m.subst(ty, it.s)))
            (cx, tc.m.pi_cod(v, Val::STAR), Ty::Type)
            (cx, u, Ty::Of(tc.m.subst(family, it.s)))
            (Kind::V, 1, _) => here.ty = Ty::Type,
            (Kind::V, _, Some(left)) => here.role = Role::Equivalence(left),
            0
            0 => (body, Ty::Unknown),
            [[_, one]] => one,
            [tc.m.quote(cx, face), body]
            _ => (tc.m.ext_app(v, dims, ty), Ty::Of(tc.m.family(ty, dims))),
            _ => here.ty = left.map_or(Ty::Unknown, Ty::Of),
            _ => Name(0),
            _ => Node::Coe(all),
            _ => Ok(None),
            _ => Ok(None),
            _ => Place {
            _ => tc.mk(Node::Sys(&rows)),
            all.push(Clause { face, number, s });
            body = tc.m.app(line, i);
            body = tc.m.force(body);
            cx = inner;
            dims.push(i);
            false => Some(tc.m.mk(Kind::V, 0, carried)),
            if kind == Kind::HComType {
            Kind::FCoe => Node::FCoe(all),
            Kind::OutS => {
            Kind::StuckCoe => self.coercion(tc, p, v),
            Kind::StuckHCom => self.composition(tc, p, v),
            Kind::StuckTCoe => self.total_coercion(tc, p, v),
            Kind::VProj | Kind::Cap => {
            let (cx, i) = tc.m.assume(cx, Val::INTERVAL);
            let (inner, i) = self.bind(tc, cx, name, Val::INTERVAL);
            let body = new.unwrap_or_else(kept);
            let dom = tc.m.quote(p.cx, sort);
            let face = tc.m.clause(it.s);
            let face = tc.m.quote(p.cx, face);
            let kept = || {
            let line = tc.m.subst(tubes.get(2 * it.face + 1), it.s);
            let name = names.get(k).copied().unwrap_or_default();
            let number = all.len() as u32 + 1;
            let of = match tc.m.view(ty) {
            let u = applied(tc, faces.get(2 * it.face + 1), it.s);
            let v = tc.m.subst(v, it.s);
            let View::ExtLam(line) = tc.m.view(body) else {
            n
            names.push(Name(tc.m.aux(body)));
            news.push(self.under(tc, (p.cx, it.s), |w, tc, cx| {
            None => Ok(None),
            Order::Round => p.former(k, p.cx, v),
            r,
            r,
            return Err(lacks_its_type(tc));
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            s,
            s,
            self.rows(tc, p.cx, (&all, &news), &under),
            self.term(tc, &first, new),
            self.term(tc, &first, new),
            self.term(tc, &first, new),
            self.term(tc, &second, cap),
            self.term(tc, &second, moved),
            self.term_under(tc, left, a),
            Some(_) => Err(not_yet(tc, "Tcoe")),
            tc.m.out().lam(name, Binder::Proof(face), body)
            tc.m.out().pi(name, dom, cod)
            tc.m.quote(p.cx, tc.m.part(v, 0)),
            tc.m.tube_names(tubes),
            true => typed.then_some(ty),
            uncovered(tc, tubes.iter().step_by(2)),
            unreachable!("a subtype")
            unreachable!("an extension type")
            View::Cube(Kind::Box) => {
            View::Cube(Kind::FCoe) => self.coercion(tc, p, v),
            View::Cube(Kind::HComType | Kind::FHCom) => self.composition(tc, p, v),
            View::Cube(Kind::V) => self.v_type(tc, p, v),
            View::Cube(Kind::VIn) => self.v_element(tc, p, v),
            View::Ext(..) => self.path_type(tc, p, v),
            View::ExtLam(_) => self.path(tc, p, v),
            View::InS(x) => {
            View::Lam(..) => tc.m.terms.binder(tc.m.text_in(f)),
            View::Sub(..) => self.subtype(tc, p, v),
            w.part(tc, Step::Word(word), &p.within(cx))
            |tc: &mut Tc, cx, it: Clause| (cx, applied(tc, u, it.s), Ty::Of(tc.m.subst(a, it.s)));
            }
            }
            }
            }
            }
            } else {
            })?);
            },
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (all, news): (&[Clause], &[Option<Tm>]),
        (cx, tc.m.run_of(&dims))
        (f, ty): (Val, Val),
        (face, word): (Val, &'static str),
        (n, names): (u32, &[Name]),
        (p, first): (&Place, usize),
        (s, here)
        (s, p): (Subst, Place),
        (sort, face): (Val, Val),
        (sort, face): (Val, Val),
        );
        );
        );
        // (its parts are numbered apart from those of the spine)
        // (the line of a stuck coercion is read as it has computed, which shows what it is stuck on)
        // (the tubes' dimension takes its place among the names, by which heads are told)
        // (the types that a `vin` may carry serve to write it; only the type of its place types its parts)
        ];
        ];
        all.iter().zip(news).map(row).collect()
        all: &[Clause],
        Class::NotYetSupported,
        code,
        cx: Cx,
        for &it in all {
        for i in (p.cx.depth..p.cx.depth + n.max(1)).map(Val::dim) {
        for k in 0..n as usize {
        for s in tc.m.clauses(it) {
        if [a, b, e] == [None; 3] {
        if new.is_none() && cap.is_none() && news.iter().all(Option::is_none) {
        if new.is_none() && moved.is_none() {
        if new.is_none() && news.iter().all(Option::is_none) {
        if new.is_none() && news.iter().all(Option::is_none) {
        if news.iter().all(Option::is_none) {
        if u.is_none() && new.is_none() {
        it.number != by.number
        let (a, rows) = (
        let (all, names) = (
        let (b, e) = (self.term(tc, &right, b), self.term_under(tc, map, e));
        let (body, of) = match n {
        let (cx, dims) = self.dimensions(tc, p.cx, (n, names));
        let (cx, dims) = self.dimensions(tc, p.cx, (n.max(1), &names));
        let (cx, i) = self.bind(tc, p.cx, name, Val::INTERVAL);
        let (cx, i) = self.bind(tc, p.cx, name, Val::INTERVAL);
        let (d, own) = (tc.m.aux(sort), sort.flags() & (SYM | META));
        let (face, u) = (tc.m.quote(p.cx, face), tc.mk(Node::Sys(&rows)));
        let (family, faces) = (tc.m.family(v, dims), tc.m.boundary(v, dims));
        let (i, a) = (
        let (line, name) = (parts.get(2), tc.m.line_name(parts.get(2)));
        let (line, name) = (parts.get(2), tc.m.line_name(parts.get(2)));
        let (mut names, mut body) = (Vec::new(), v);
        let (ty, params) = tc.m.function(sort);
        let (ty, tubes) = (parts.get(2), parts.from(4));
        let (u, new) = (self.term_under(tc, left, u), self.term(tc, &right, new));
        let [a, b] = [1, 2].map(|k| if typed { tc.m.part(ty, k) } else { Val::NONE });
        let [r, s] = [0, 1].map(|k| tc.m.quote(p.cx, parts.get(k)));
        let [r, s] = [0, 1].map(|k| tc.m.quote(p.cx, parts.get(k)));
        let a = self.part_under(tc, "V type's left type", left)?;
        let all = [
        let all = clauses(tc, [face]);
        let all = uncovered(tc, [face]);
        let all = uncovered(tc, faces.iter().step_by(2));
        let along = tc.m.app(line, i);
        let b = self.part(tc, Step::Word("V type's right type"), &right)?;
        let cap = self.part(tc, Step::Word("cap of a composition"), &second)?;
        let carried = [0, 3, 4, 5].map(|k| tc.m.part(v, k));
        let cx = self.bind(tc, p.cx, name, sort).0;
        let cx = self.bind(tc, p.cx, name, sort).0;
        let e = self.part_under(tc, "V type's equivalence", map)?;
        let face = tc.m.cof_eq(tc.m.part(v, 0), Val::ZERO);
        let family = self.term(tc, &first, new);
        let first = p.former(0, cx, family);
        let first = p.former(0, cx, if stuck { tc.m.force(along) } else { along });
        let first = p.former(0, p.cx, a);
        let first = p.former(0, p.cx, ty);
        let front = [
        let front = tc.m.parts(sort).to(2 + tc.m.params(sort).len()).iter();
        let kept = || self.under(tc, (p.cx, s), |w, tc, cx| w.term(tc, &p.within(cx), None));
        let kind = tc.m.kind(v);
        let left = left.some().map(|it| applied(tc, it, s));
        let left = Self::on_the_left(tc, p, (v, 1), a);
        let left = Self::on_the_left(tc, p, (v, 1), Val::NONE);
        let line = Self::fixed(&p.within(cx), (0, sort), tc.m.along(ty, params, false));
        let map = Self::on_the_left(tc, p, (v, 3), tc.m.part(v, 1));
        let moved = self.part(tc, step, &moved)?;
        let moved = self.part(tc, Step::Word("argument of a coercion"), &second)?;
        let moved = Self::fixed(p, (1, parts.get(3)), tc.m.type_of(parts.get(3)));
        let mut dims = Vec::new();
        let mut here = p.part(k, applied(tc, tc.m.part(v, k), s), Ty::Unknown);
        let mut news = Vec::new();
        let n = if let View::Ext(n, ..) = tc.m.view(ty) {
        let name = match tc.m.view(f) {
        let name = tc.m.terms.binder(tc.m.text_in(v));
        let names = tc.m.terms.dimensions(tc.m.text_in(v));
        let names = Vec::from_iter(all.iter().map(|it| names[it.face]));
        let new = self.part(tc, step, &p.part(0, body, of).within(cx))?;
        let new = self.part(tc, Step::Word("base of the subtype"), &first)?;
        let new = self.part(tc, Step::Word("family of the path type"), &first)?;
        let new = self.part(tc, Step::Word("right component of a vin"), &right)?;
        let new = self.part(tc, Step::Word("type line of a coercion"), &first)?;
        let new = self.part(tc, Step::Word("type of a composition"), &first)?;
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, "codomain"), &under)?;
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, word), &under)?;
        let news = self.under_each(tc, (&p.within(cx), 0), &all, step, &under)?;
        let news = self.under_each(tc, (p, 0), &all, step, &under)?;
        let news = self.under_each(tc, (p, 0), &all, |_| Step::Word(word), under)?;
        let news = self.under_each(tc, (p, 1), &all, step, &under)?;
        let node = match tc.m.kind(v) {
        let of = |kind, ty| {
        let over = |t, &name| tc.m.out().named(Node::ExtLam(t), &[name]);
        let p = &p.part(usize::MAX, v, Ty::Unknown);
        let parts = tc.m.parts(v);
        let parts = tc.m.parts(v);
        let parts = tc.m.parts(v);
        let right = p.former(2, p.cx, tc.m.part(v, 2));
        let right = p.part(2, tc.m.part(v, 2), Ty::known(b));
        let role = Role::Waited;
        let row = |(&it, new): (&Clause, &Option<Tm>)| {
        let rows = self.rows(tc, cx, (&all, &news), &under);
        let rows = self.rows(tc, p.cx, (&all, &news), &under);
        let rows = self.rows(tc, p.cx, (&all, &news), under);
        let s = tc.m.clauses(face).next().expect("a variable may be 0");
        let second = p.part(1, parts.get(3), of(kind, ty));
        let second = p.part(1, parts.get(3), Ty::Of(tc.m.app(line, parts.get(0))));
        let Some(Node::V([i, a, b, e])) = written.map(|t| tc.m.node(t)) else {
        let sort = tc.m.app(line, i);
        let sort = tc.m.force(sort);
        let sort = tc.m.make(Kind::DataPart, Tag::Lam, d, own, front);
        let step = Step::Word("body of a path abstraction");
        let step = Step::Word("parameter line of a stuck total-space coercion");
        let step = Step::Word("under a stuck total-space coercion");
        let step = |k| Step::Clause("face", "of the path type", k);
        let step = |k| Step::Clause("face", "of the subtype", k);
        let step = |k| Step::Clause("tube", "of a composition", k);
        let stuck = tc.m.kind(v) == Kind::StuckCoe;
        let ty = match typed || carried.contains(&Val::NONE) {
        let ty = Self::former(tc, p);
        let ty = Self::former(tc, p);
        let typed = tc.m.kind_of(ty) == Some(Kind::V);
        let u = self.part_under(tc, "left component of a vin", left)?;
        let under =
        let under = |tc: &mut Tc, cx, it: Clause| {
        let under = |tc: &mut Tc, cx, it: Clause| {
        let under = |tc: &mut Tc, cx, it: Clause| {
        let under = |tc: &mut Tc, cx, it: Clause| {
        let View::Ext(n, ..) = tc.m.view(v) else {
        let View::Sub(a, face, u) = tc.m.view(v) else {
        let word = "body under a hypothesis";
        let written = ty.map(|ty| tc.without_lets(p.cx, ty));
        match (tc.m.kind(v), k, left) {
        match S::ORDER {
        match self.part(tc, step, &line)?.or(moved) {
        match tc.m.kind(v) {
        match tc.m.view(v) {
        mut cx: Cx,
        names.resize(n.max(1) as usize, Name(0));
        new.unwrap_or_else(kept)
        Ok(new.map(|body| {
        Ok(new.map(|cod| {
        Ok(new.map(|t| names.iter().rfold(t, over)))
        Ok(news)
        Ok(Some(match rows[..] {
        Ok(Some(tc.m.out().named(node, &[name])))
        Ok(Some(tc.m.out().named(Node::Ext(n, family, &rows), names)))
        Ok(Some(tc.m.out().named(Node::HCom(front, &rows), &names)))
        Ok(Some(tc.mk(Node::Sub(a, face, u))))
        Ok(Some(tc.mk(Node::V([i, a, b, e]))))
        Ok(Some(tc.mk(Node::VIn([i, a, b, e, u, new]))))
        p: &Place,
        p: &Place,
        p: &Place,
        Refusal::NotYetSupported,
        self.bind(tc, p.cx, Name(0), Val::INTERVAL);
        self.under(tc, (p.cx, s), |w, tc, cx| {
        step: impl Fn(u32) -> Step,
        tc.at,
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc<'_, 'h>,
        under: Under,
        under: Under,
        under: Under,
        v: Val,
        word: &'static str,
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
        })
        }))
        }))
        }))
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
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    )
    ) -> (Cx, Run<'h>) {
    ) -> Res<Option<Tm>> {
    ) -> Res<Option<Tm>> {
    ) -> Res<Option<Tm>> {
    ) -> Res<Option<Tm>> {
    ) -> Res<Vec<Option<Tm>>> {
    ) -> Vec<[Tm; 2]> {
    .with("beneath", Part::Word(beneath))
    /// `part`, under the face that `s` solves.
    /// `term`, likewise.
    /// A form of the cube that is not neutral. A `box` is not searched, and its place is noted as skipped.
    /// A function of a proof of `face`. `ty`: the head form of its type, or `NONE`.
    /// A function type whose domain `sort` is the proofs of `face`.
    /// A path abstraction, entered under as many dimensions as its type has; under one, if the type is not known.
    /// from 1, among the clauses of all these faces, those that are left out too; a place is told by it
    /// It is visited to refuse a change, not to be written. Its line is visited as the sort at its parameters, without the indices.
    /// New variables for `n` dimensions.
    /// or `NONE`. The equivalence gets no type, so it is never an occurrence: the result would be ill typed.
    /// Part `k` of a V type or of a `vin`, which is a partial element where the dimension is 0, as a place under that face. `left`: the left type,
    /// The body under a hypothesis, if it has changed: a system, unless the face is one clause. The context of `p` has the proof's variable.
    /// The inside of a stuck form at the head of a spine. A change beneath `vproj`, `cap` or `tcoe` is refused.
    /// The rows of a system in `cx`: each clause with what stands under it, changed or not.
    /// What a stuck form stands on. A search tests it, without η. A round gets it as a type, since those it walks and does not offer.
    /// What has become of the value under each clause. Clause number `n` is part `first + n` of `p`.
    /// what solves the clause
    /// which of the form's faces it belongs to, from 0
    all
    face: usize,
    fn coercion(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn composition(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn dimensions<'h>(
    fn fixed(p: &Place, (k, v): (usize, Val), ty: Val) -> Place {
    fn on_the_left(tc: &mut Tc, p: &Place, (v, k): (Val, usize), left: Val) -> (Subst, Place) {
    fn part_under(
    fn path(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn path_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn rows(
    fn subtype(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn term_under(&mut self, tc: &mut Tc, (s, p): (Subst, Place), new: Option<Tm>) -> Tm {
    fn total_coercion(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn under_a_hypothesis(
    fn under_each(
    fn v_element(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    fn v_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    for (face, it) in faces.into_iter().enumerate() {
    let all = clauses(tc, faces);
    let code = "tactic-occurrence-cannot-be-abstracted-yet";
    let mut all = Vec::new();
    let mut covers = |it: &Clause, by: &Clause| {
    let mut no = not_yet(tc, "VprojOrCap");
    let u = tc.m.subst(u, s);
    no
    no.says_little = Some(antt_tree::call::No::STANDS);
    No::new(
    number: u32,
    pub(super) fn body_under_a_hypothesis(
    pub(super) fn head_of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    pub(super) fn of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    pub(super) fn type_under_a_hypothesis(
    s: Subst,
    tc.m.app(u, Val::STAR)
    Vec::from_iter((all.iter().copied()).filter(|it| !all.iter().any(|by| covers(it, by))))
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
    }
    }
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The forms of the cube. What stands under a face is visited, and written back, clause by clause. Dimensions and faces are no places.
/// A clause of a face.
/// Given the context under a clause: what stands there, with its own context and its type.
/// The clauses that no other covers; of equal ones, the first.
/// The refusal of a change beneath a form that cannot be written anew.
/// The refusal where a form cannot be written for want of its type. No further try goes past it.
/// The value of a partial element under a clause of its face.
fn applied(tc: &mut Tc, u: Val, s: Subst) -> Val {
fn clauses(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
fn not_yet(tc: &Tc, beneath: &'static str) -> Box<No> {
fn uncovered(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
impl<S: Seeker> Walk<'_, S> {
pub(super) fn lacks_its_type(tc: &Tc) -> Box<No> {
struct Clause {
type Under<'f> = &'f dyn Fn(&mut Tc, Cx, Clause) -> (Cx, Val, Ty);
use antt_values::value::{META, SYM};
use antt_values::{Binder, Cx, Kind, Name, Node, Run, Subst, Tag, Tm, Val, View};
use crate::no::{Class, Part};
use crate::{Kind as Refusal, No, Res, Tc};
use super::told::Step;
use super::Ty;
use super::visit::{Order, Place, Role, Seeker, Walk};
}
}
}
}
}
}
}
