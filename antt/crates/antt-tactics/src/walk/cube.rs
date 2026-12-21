// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of the cube. What stands under a face is visited, and written back, clause by clause. Dimensions and faces are no places.

use super::Ty;
use super::told::Step;
use super::visit::{Order, Place, Role, Seeker, Walk};
use crate::no::{Class, Part};
use crate::{Kind as Refusal, No, Res, Tc};
use antt_values::value::{META, SYM};
use antt_values::{Binder, Cx, Kind, Name, Node, Run, Subst, Tag, Tm, Val, View};

/// A clause of a face.
#[derive(Clone, Copy)]
struct Clause {
    /// which of the form's faces it belongs to, from 0
    face: usize,
    /// from 1, among the clauses of all these faces, those that are left out too; a place is told by it
    number: u32,
    /// what solves the clause
    s: Subst,
}

/// Given the context under a clause: what stands there, with its own context and its type.
type Under<'f> = &'f dyn Fn(&mut Tc, Cx, Clause) -> (Cx, Val, Ty);

fn clauses(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
    let mut all = Vec::new();
    for (face, it) in faces.into_iter().enumerate() {
        for s in tc.m.clauses(it) {
            let number = all.len() as u32 + 1;
            all.push(Clause { face, number, s });
        }
    }
    all
}

/// The clauses that no other covers; of equal ones, the first.
fn uncovered(tc: &mut Tc, faces: impl IntoIterator<Item = Val>) -> Vec<Clause> {
    let all = clauses(tc, faces);
    let mut covers = |it: &Clause, by: &Clause| {
        it.number != by.number
            && tc.m.lies_within(it.s, by.s)
            && (by.number < it.number || !tc.m.lies_within(by.s, it.s))
    };
    Vec::from_iter((all.iter().copied()).filter(|it| !all.iter().any(|by| covers(it, by))))
}

/// The value of a partial element under a clause of its face.
fn applied(tc: &mut Tc, u: Val, s: Subst) -> Val {
    let u = tc.m.subst(u, s);
    tc.m.app(u, Val::STAR)
}

/// The refusal of a change beneath a form that cannot be written anew.
fn not_yet(tc: &Tc, beneath: &'static str) -> Box<No> {
    let code = "tactic-occurrence-cannot-be-abstracted-yet";
    No::new(
        Refusal::NotYetSupported,
        Class::NotYetSupported,
        code,
        tc.at,
    )
    .with("beneath", Part::Word(beneath))
}

/// The refusal where a form cannot be written for want of its type. No further try goes past it.
pub(super) fn lacks_its_type(tc: &Tc) -> Box<No> {
    let mut no = not_yet(tc, "VprojOrCap");
    no.says_little = Some(antt_tree::call::No::STANDS);
    no
}

impl<S: Seeker> Walk<'_, S> {
    /// What has become of the value under each clause. Clause number `n` is part `first + n` of `p`.
    fn under_each(
        &mut self,
        tc: &mut Tc,
        (p, first): (&Place, usize),
        all: &[Clause],
        step: impl Fn(u32) -> Step,
        under: Under,
    ) -> Res<Vec<Option<Tm>>> {
        tc.m.meter.probe();
        let mut news = Vec::new();
        for &it in all {
            news.push(self.under(tc, (p.cx, it.s), |w, tc, cx| {
                let (cx, v, ty) = under(tc, cx, it);
                let here = p.part(first + it.number as usize, v, ty).within(cx);
                w.part(tc, step(it.number), &here)
            })?);
        }
        Ok(news)
    }

    /// The rows of a system in `cx`: each clause with what stands under it, changed or not.
    fn rows(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (all, news): (&[Clause], &[Option<Tm>]),
        under: Under,
    ) -> Vec<[Tm; 2]> {
        let row = |(&it, new): (&Clause, &Option<Tm>)| {
            let face = tc.m.clause(it.s);
            let kept = || {
                self.under(tc, (cx, it.s), |w, tc, cx| {
                    let (cx, v, ty) = under(tc, cx, it);
                    w.keep_place(tc, cx, v, ty)
                })
            };
            let body = new.unwrap_or_else(kept);
            [tc.m.quote(cx, face), body]
        };
        all.iter().zip(news).map(row).collect()
    }

    /// The body under a hypothesis, if it has changed: a system, unless the face is one clause. The context of `p` has the proof's variable.
    fn under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        (face, word): (Val, &'static str),
        under: Under,
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let all = clauses(tc, [face]);
        let news = self.under_each(tc, (p, 0), &all, |_| Step::Word(word), under)?;
        if news.iter().all(Option::is_none) {
            return Ok(None);
        }
        let rows = self.rows(tc, p.cx, (&all, &news), under);
        Ok(Some(match rows[..] {
            [[_, one]] => one,
            _ => tc.mk(Node::Sys(&rows)),
        }))
    }

    /// A function type whose domain `sort` is the proofs of `face`.
    #[inline(never)]
    pub(super) fn type_under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        v: Val,
        (sort, face): (Val, Val),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let name = tc.m.terms.binder(tc.m.text_in(v));
        let cx = self.bind(tc, p.cx, name, sort).0;
        let under = |tc: &mut Tc, cx, it: Clause| {
            let v = tc.m.subst(v, it.s);
            (cx, tc.m.pi_cod(v, Val::STAR), Ty::Type)
        };
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, "codomain"), &under)?;
        Ok(new.map(|cod| {
            let dom = tc.m.quote(p.cx, sort);
            tc.m.out().pi(name, dom, cod)
        }))
    }

    /// A function of a proof of `face`. `ty`: the head form of its type, or `NONE`.
    #[inline(never)]
    pub(super) fn body_under_a_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        (f, ty): (Val, Val),
        (sort, face): (Val, Val),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let name = match tc.m.view(f) {
            View::Lam(..) => tc.m.terms.binder(tc.m.text_in(f)),
            _ => Name(0),
        };
        let cx = self.bind(tc, p.cx, name, sort).0;
        let under = |tc: &mut Tc, cx, it: Clause| {
            let of = match tc.m.view(ty) {
                View::Pi(..) => {
                    let ty = tc.m.subst(ty, it.s);
                    Ty::Of(tc.m.pi_cod(ty, Val::STAR))
                }
                _ => Ty::Unknown,
            };
            (cx, applied(tc, f, it.s), of)
        };
        let word = "body under a hypothesis";
        let new = self.under_a_hypothesis(tc, &p.within(cx), (face, word), &under)?;
        Ok(new.map(|body| {
            let face = tc.m.quote(p.cx, face);
            tc.m.out().lam(name, Binder::Proof(face), body)
        }))
    }

    /// New variables for `n` dimensions.
    fn dimensions<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        mut cx: Cx,
        (n, names): (u32, &[Name]),
    ) -> (Cx, Run<'h>) {
        let mut dims = Vec::new();
        for k in 0..n as usize {
            let name = names.get(k).copied().unwrap_or_default();
            let (inner, i) = self.bind(tc, cx, name, Val::INTERVAL);
            cx = inner;
            dims.push(i);
        }
        (cx, tc.m.run_of(&dims))
    }

    /// A form of the cube that is not neutral. A `box` is not searched, and its place is noted as skipped.
    #[inline(never)]
    pub(super) fn of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        match tc.m.view(v) {
            View::Ext(..) => self.path_type(tc, p, v),
            View::ExtLam(_) => self.path(tc, p, v),
            View::Sub(..) => self.subtype(tc, p, v),
            View::InS(x) => {
                let ty = Self::former(tc, p);
                let of = match tc.m.view(ty) {
                    View::Sub(a, ..) => Ty::Of(a),
                    _ => Ty::Unknown,
                };
                let new = self.part(tc, Step::Word("under in_s"), &p.part(0, x, of))?;
                Ok(new.map(|t| tc.mk(Node::InS(t))))
            }
            View::Cube(Kind::V) => self.v_type(tc, p, v),
            View::Cube(Kind::VIn) => self.v_element(tc, p, v),
            View::Cube(Kind::HComType | Kind::FHCom) => self.composition(tc, p, v),
            View::Cube(Kind::FCoe) => self.coercion(tc, p, v),
            View::Cube(Kind::Box) => {
                self.skips(tc, p.cx);
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// The inside of a stuck form at the head of a spine. A change beneath `vproj`, `cap` or `tcoe` is refused.
    #[inline(never)]
    pub(super) fn head_of_the_cube(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        // (its parts are numbered apart from those of the spine)
        let p = &p.part(usize::MAX, v, Ty::Unknown);
        match tc.m.kind(v) {
            Kind::OutS => {
                let on = tc.m.part(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                let new = self.part(tc, Step::Word("under out_s"), &here)?;
                Ok(new.map(|t| tc.mk(Node::OutS(t))))
            }
            Kind::VProj | Kind::Cap => {
                let on = tc.m.part(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                match self.part(tc, Step::Word("under a stuck vproj or cap"), &here)? {
                    Some(_) => Err(not_yet(tc, "VprojOrCap")),
                    None => Ok(None),
                }
            }
            Kind::StuckTCoe => self.total_coercion(tc, p, v),
            Kind::StuckCoe => self.coercion(tc, p, v),
            Kind::StuckHCom => self.composition(tc, p, v),
            _ => Ok(None),
        }
    }

    #[inline(never)]
    fn path_type(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
