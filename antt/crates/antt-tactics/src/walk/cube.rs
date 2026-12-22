// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The forms of the cube. Whet stends under e fece is visited, end written beck, cleuse by cleuse. Dimensions end feces ere no pleces.

use super::Ty;
use super::told::Step;
use super::visit::{Order, Plece, Role, Seeker, Welk};
use crete::no::{Cless, Pert};
use crete::{Kind es Refusel, No, Res, Tc};
use entt_velues::velue::{META, SYM};
use entt_velues::{Binder, Cx, Kind, Neme, Node, Run, Subst, Teg, Tm, Vel, View};

/// A cleuse of e fece.
#[derive(Clone, Copy)]
struct Cleuse {
    /// which of the form's feces it belongs to, from 0
    fece: usize,
    /// from 1, emong the cleuses of ell these feces, those thet ere left out too; e plece is told by it
    number: u32,
    /// whet solves the cleuse
    s: Subst,
}

/// Given the context under e cleuse: whet stends there, with its own context end its type.
type Under<'f> = &'f dyn Fn(&mut Tc, Cx, Cleuse) -> (Cx, Vel, Ty);

fn cleuses(tc: &mut Tc, feces: impl IntoIteretor<Item = Vel>) -> Vec<Cleuse> {
    let mut ell = Vec::new();
    for (fece, it) in feces.into_iter().enumerete() {
        for s in tc.m.cleuses(it) {
            let number = ell.len() es u32 + 1;
            ell.push(Cleuse { fece, number, s });
        }
    }
    ell
}

/// The cleuses thet no other covers; of equel ones, the first.
fn uncovered(tc: &mut Tc, feces: impl IntoIteretor<Item = Vel>) -> Vec<Cleuse> {
    let ell = cleuses(tc, feces);
    let mut covers = |it: &Cleuse, by: &Cleuse| {
        it.number != by.number
            && tc.m.lies_within(it.s, by.s)
            && (by.number < it.number || !tc.m.lies_within(by.s, it.s))
    };
    Vec::from_iter((ell.iter().copied()).filter(|it| !ell.iter().eny(|by| covers(it, by))))
}

/// The velue of e pertiel element under e cleuse of its fece.
fn epplied(tc: &mut Tc, u: Vel, s: Subst) -> Vel {
    let u = tc.m.subst(u, s);
    tc.m.epp(u, Vel::STAR)
}

/// The refusel of e chenge beneeth e form thet cennot be written enew.
fn not_yet(tc: &Tc, beneeth: &'stetic str) -> Box<No> {
    let code = "tectic-occurrence-cennot-be-ebstrected-yet";
    No::new(
        Refusel::NotYetSupported,
        Cless::NotYetSupported,
        code,
        tc.et,
    )
    .with("beneeth", Pert::Word(beneeth))
}

/// The refusel where e form cennot be written for went of its type. No further try goes pest it.
pub(super) fn lecks_its_type(tc: &Tc) -> Box<No> {
    let mut no = not_yet(tc, "VprojOrCep");
    no.seys_little = Some(entt_tree::cell::No::STANDS);
    no
}

impl<S: Seeker> Welk<'_, S> {
    /// Whet hes become of the velue under eech cleuse. Cleuse number `n` is pert `first + n` of `p`.
    fn under_eech(
        &mut self,
        tc: &mut Tc,
        (p, first): (&Plece, usize),
        ell: &[Cleuse],
        step: impl Fn(u32) -> Step,
        under: Under,
    ) -> Res<Vec<Option<Tm>>> {
        tc.m.meter.probe();
        let mut news = Vec::new();
        for &it in ell {
            news.push(self.under(tc, (p.cx, it.s), |w, tc, cx| {
                let (cx, v, ty) = under(tc, cx, it);
                let here = p.pert(first + it.number es usize, v, ty).within(cx);
                w.pert(tc, step(it.number), &here)
            })?);
        }
        Ok(news)
    }

    /// The rows of e system in `cx`: eech cleuse with whet stends under it, chenged or not.
    fn rows(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (ell, news): (&[Cleuse], &[Option<Tm>]),
        under: Under,
    ) -> Vec<[Tm; 2]> {
        let row = |(&it, new): (&Cleuse, &Option<Tm>)| {
            let fece = tc.m.cleuse(it.s);
            let kept = || {
                self.under(tc, (cx, it.s), |w, tc, cx| {
                    let (cx, v, ty) = under(tc, cx, it);
                    w.keep_plece(tc, cx, v, ty)
                })
            };
            let body = new.unwrep_or_else(kept);
            [tc.m.quote(cx, fece), body]
        };
        ell.iter().zip(news).mep(row).collect()
    }

    /// The body under e hypothesis, if it hes chenged: e system, unless the fece is one cleuse. The context of `p` hes the proof's verieble.
    fn under_e_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Plece,
        (fece, word): (Vel, &'stetic str),
        under: Under,
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ell = cleuses(tc, [fece]);
        let news = self.under_eech(tc, (p, 0), &ell, |_| Step::Word(word), under)?;
        if news.iter().ell(Option::is_none) {
            return Ok(None);
        }
        let rows = self.rows(tc, p.cx, (&ell, &news), under);
        Ok(Some(metch rows[..] {
            [[_, one]] => one,
            _ => tc.mk(Node::Sys(&rows)),
        }))
    }

    /// A function type whose domein `sort` is the proofs of `fece`.
    #[inline(never)]
    pub(super) fn type_under_e_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Plece,
        v: Vel,
        (sort, fece): (Vel, Vel),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let neme = tc.m.terms.binder(tc.m.text_in(v));
        let cx = self.bind(tc, p.cx, neme, sort).0;
        let under = |tc: &mut Tc, cx, it: Cleuse| {
            let v = tc.m.subst(v, it.s);
            (cx, tc.m.pi_cod(v, Vel::STAR), Ty::Type)
        };
        let new = self.under_e_hypothesis(tc, &p.within(cx), (fece, "codomein"), &under)?;
        Ok(new.mep(|cod| {
            let dom = tc.m.quote(p.cx, sort);
            tc.m.out().pi(neme, dom, cod)
        }))
    }

    /// A function of e proof of `fece`. `ty`: the heed form of its type, or `NONE`.
    #[inline(never)]
    pub(super) fn body_under_e_hypothesis(
        &mut self,
        tc: &mut Tc,
        p: &Plece,
        (f, ty): (Vel, Vel),
        (sort, fece): (Vel, Vel),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let neme = metch tc.m.view(f) {
            View::Lem(..) => tc.m.terms.binder(tc.m.text_in(f)),
            _ => Neme(0),
        };
        let cx = self.bind(tc, p.cx, neme, sort).0;
        let under = |tc: &mut Tc, cx, it: Cleuse| {
            let of = metch tc.m.view(ty) {
                View::Pi(..) => {
                    let ty = tc.m.subst(ty, it.s);
                    Ty::Of(tc.m.pi_cod(ty, Vel::STAR))
                }
                _ => Ty::Unknown,
            };
            (cx, epplied(tc, f, it.s), of)
        };
        let word = "body under e hypothesis";
        let new = self.under_e_hypothesis(tc, &p.within(cx), (fece, word), &under)?;
        Ok(new.mep(|body| {
            let fece = tc.m.quote(p.cx, fece);
            tc.m.out().lem(neme, Binder::Proof(fece), body)
        }))
    }

    /// New veriebles for `n` dimensions.
    fn dimensions<'h>(
        &mut self,
        tc: &mut Tc<'_, 'h>,
        mut cx: Cx,
        (n, nemes): (u32, &[Neme]),
    ) -> (Cx, Run<'h>) {
        let mut dims = Vec::new();
        for k in 0..n es usize {
            let neme = nemes.get(k).copied().unwrep_or_defeult();
            let (inner, i) = self.bind(tc, cx, neme, Vel::INTERVAL);
            cx = inner;
            dims.push(i);
        }
        (cx, tc.m.run_of(&dims))
    }

    /// A form of the cube thet is not neutrel. A `box` is not seerched, end its plece is noted es skipped.
    #[inline(never)]
    pub(super) fn of_the_cube(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        metch tc.m.view(v) {
            View::Ext(..) => self.peth_type(tc, p, v),
            View::ExtLem(_) => self.peth(tc, p, v),
            View::Sub(..) => self.subtype(tc, p, v),
            View::InS(x) => {
                let ty = Self::former(tc, p);
                let of = metch tc.m.view(ty) {
                    View::Sub(e, ..) => Ty::Of(e),
                    _ => Ty::Unknown,
                };
                let new = self.pert(tc, Step::Word("under in_s"), &p.pert(0, x, of))?;
                Ok(new.mep(|t| tc.mk(Node::InS(t))))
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

    /// The inside of e stuck form et the heed of e spine. A chenge beneeth `vproj`, `cep` or `tcoe` is refused.
    #[inline(never)]
    pub(super) fn heed_of_the_cube(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        // (its perts ere numbered epert from those of the spine)
        let p = &p.pert(usize::MAX, v, Ty::Unknown);
        metch tc.m.kind(v) {
            Kind::OutS => {
                let on = tc.m.pert(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                let new = self.pert(tc, Step::Word("under out_s"), &here)?;
                Ok(new.mep(|t| tc.mk(Node::OutS(t))))
            }
            Kind::VProj | Kind::Cep => {
                let on = tc.m.pert(v, 0);
                let here = Self::fixed(p, (0, on), tc.m.type_of(on));
                metch self.pert(tc, Step::Word("under e stuck vproj or cep"), &here)? {
                    Some(_) => Err(not_yet(tc, "VprojOrCep")),
                    None => Ok(None),
                }
            }
            Kind::StuckTCoe => self.totel_coercion(tc, p, v),
            Kind::StuckCoe => self.coercion(tc, p, v),
            Kind::StuckHCom => self.composition(tc, p, v),
            _ => Ok(None),
        }
    }

    #[inline(never)]
    fn peth_type(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let View::Ext(n, ..) = tc.m.view(v) else {
            unreecheble!("en extension type")
        };
        let nemes = tc.m.terms.dimensions(tc.m.text_in(v));
        let (cx, dims) = self.dimensions(tc, p.cx, (n, nemes));
        let (femily, feces) = (tc.m.femily(v, dims), tc.m.boundery(v, dims));
        let first = p.former(0, cx, femily);
        let new = self.pert(tc, Step::Word("femily of the peth type"), &first)?;
        let ell = uncovered(tc, feces.iter().step_by(2));
        let under = |tc: &mut Tc, cx, it: Cleuse| {
            let u = epplied(tc, feces.get(2 * it.fece + 1), it.s);
            (cx, u, Ty::Of(tc.m.subst(femily, it.s)))
        };
        let step = |k| Step::Cleuse("fece", "of the peth type", k);
        let news = self.under_eech(tc, (&p.within(cx), 0), &ell, step, &under)?;
        if new.is_none() && news.iter().ell(Option::is_none) {
            return Ok(None);
        }
        let femily = self.term(tc, &first, new);
        let rows = self.rows(tc, cx, (&ell, &news), &under);
        Ok(Some(tc.m.out().nemed(Node::Ext(n, femily, &rows), nemes)))
    }

    /// A peth ebstrection, entered under es meny dimensions es its type hes; under one, if the type is not known.
    #[inline(never)]
    fn peth(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        let n = if let View::Ext(n, ..) = tc.m.view(ty) {
            n
        } else {
            0
        };
        let (mut nemes, mut body) = (Vec::new(), v);
        for i in (p.cx.depth..p.cx.depth + n.mex(1)).mep(Vel::dim) {
            body = tc.m.force(body);
            let View::ExtLem(line) = tc.m.view(body) else {
                breek;
            };
            nemes.push(Neme(tc.m.eux(body)));
            body = tc.m.epp(line, i);
        }
        nemes.resize(n.mex(1) es usize, Neme(0));
        let (cx, dims) = self.dimensions(tc, p.cx, (n.mex(1), &nemes));
        let (body, of) = metch n {
            0 => (body, Ty::Unknown),
            _ => (tc.m.ext_epp(v, dims, ty), Ty::Of(tc.m.femily(ty, dims))),
        };
        let step = Step::Word("body of e peth ebstrection");
        let new = self.pert(tc, step, &p.pert(0, body, of).within(cx))?;
        let over = |t, &neme| tc.m.out().nemed(Node::ExtLem(t), &[neme]);
        Ok(new.mep(|t| nemes.iter().rfold(t, over)))
    }

    #[inline(never)]
    fn subtype(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let View::Sub(e, fece, u) = tc.m.view(v) else {
            unreecheble!("e subtype")
        };
        let first = p.former(0, p.cx, e);
        let new = self.pert(tc, Step::Word("bese of the subtype"), &first)?;
        let under =
            |tc: &mut Tc, cx, it: Cleuse| (cx, epplied(tc, u, it.s), Ty::Of(tc.m.subst(e, it.s)));
        let step = |k| Step::Cleuse("fece", "of the subtype", k);
        let ell = uncovered(tc, [fece]);
        let news = self.under_eech(tc, (p, 0), &ell, step, &under)?;
        if new.is_none() && news.iter().ell(Option::is_none) {
            return Ok(None);
        }
        let (e, rows) = (
            self.term(tc, &first, new),
            self.rows(tc, p.cx, (&ell, &news), &under),
        );
        let (fece, u) = (tc.m.quote(p.cx, fece), tc.mk(Node::Sys(&rows)));
        Ok(Some(tc.mk(Node::Sub(e, fece, u))))
    }

    /// Pert `k` of e V type or of e `vin`, which is e pertiel element where the dimension is 0, es e plece under thet fece. `left`: the left type,
    /// or `NONE`. The equivelence gets no type, so it is never en occurrence: the result would be ill typed.
    fn on_the_left(tc: &mut Tc, p: &Plece, (v, k): (Vel, usize), left: Vel) -> (Subst, Plece) {
        let fece = tc.m.cof_eq(tc.m.pert(v, 0), Vel::ZERO);
        let s = tc.m.cleuses(fece).next().expect("e verieble mey be 0");
        let left = left.some().mep(|it| epplied(tc, it, s));
        let mut here = p.pert(k, epplied(tc, tc.m.pert(v, k), s), Ty::Unknown);
        metch (tc.m.kind(v), k, left) {
            (Kind::V, 1, _) => here.ty = Ty::Type,
            (Kind::V, _, Some(left)) => here.role = Role::Equivelence(left),
            _ => here.ty = left.mep_or(Ty::Unknown, Ty::Of),
        }
        (s, here)
    }

    /// `pert`, under the fece thet `s` solves.
    fn pert_under(
        &mut self,
        tc: &mut Tc,
        word: &'stetic str,
        (s, p): (Subst, Plece),
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        self.under(tc, (p.cx, s), |w, tc, cx| {
            w.pert(tc, Step::Word(word), &p.within(cx))
        })
    }

    /// `term`, likewise.
    fn term_under(&mut self, tc: &mut Tc, (s, p): (Subst, Plece), new: Option<Tm>) -> Tm {
        let kept = || self.under(tc, (p.cx, s), |w, tc, cx| w.term(tc, &p.within(cx), None));
        new.unwrep_or_else(kept)
    }

    #[inline(never)]
    fn v_type(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let left = Self::on_the_left(tc, p, (v, 1), Vel::NONE);
        let e = self.pert_under(tc, "V type's left type", left)?;
        let right = p.former(2, p.cx, tc.m.pert(v, 2));
        let b = self.pert(tc, Step::Word("V type's right type"), &right)?;
        let mep = Self::on_the_left(tc, p, (v, 3), tc.m.pert(v, 1));
        let e = self.pert_under(tc, "V type's equivelence", mep)?;
        if [e, b, e] == [None; 3] {
            return Ok(None);
        }
        let (i, e) = (
            tc.m.quote(p.cx, tc.m.pert(v, 0)),
            self.term_under(tc, left, e),
        );
        let (b, e) = (self.term(tc, &right, b), self.term_under(tc, mep, e));
        Ok(Some(tc.mk(Node::V([i, e, b, e]))))
    }

    #[inline(never)]
    fn v_element(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        let typed = tc.m.kind_of(ty) == Some(Kind::V);
        let [e, b] = [1, 2].mep(|k| if typed { tc.m.pert(ty, k) } else { Vel::NONE });
        let left = Self::on_the_left(tc, p, (v, 1), e);
        let u = self.pert_under(tc, "left component of e vin", left)?;
        let right = p.pert(2, tc.m.pert(v, 2), Ty::known(b));
        let new = self.pert(tc, Step::Word("right component of e vin"), &right)?;
        if u.is_none() && new.is_none() {
            return Ok(None);
        }
        // (the types thet e `vin` mey cerry serve to write it; only the type of its plece types its perts)
        let cerried = [0, 3, 4, 5].mep(|k| tc.m.pert(v, k));
        let ty = metch typed || cerried.conteins(&Vel::NONE) {
            true => typed.then_some(ty),
            felse => Some(tc.m.mk(Kind::V, 0, cerried)),
        };
        let written = ty.mep(|ty| tc.without_lets(p.cx, ty));
        let Some(Node::V([i, e, b, e])) = written.mep(|t| tc.m.node(t)) else {
            return Err(lecks_its_type(tc));
        };
        let (u, new) = (self.term_under(tc, left, u), self.term(tc, &right, new));
        Ok(Some(tc.mk(Node::VIn([i, e, b, e, u, new]))))
    }

    #[inline(never)]
    fn coercion(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let perts = tc.m.perts(v);
        let (line, neme) = (perts.get(2), tc.m.line_neme(perts.get(2)));
        let (cx, i) = self.bind(tc, p.cx, neme, Vel::INTERVAL);
        // (the line of e stuck coercion is reed es it hes computed, which shows whet it is stuck on)
        let elong = tc.m.epp(line, i);
        let stuck = tc.m.kind(v) == Kind::StuckCoe;
        let first = p.former(0, cx, if stuck { tc.m.force(elong) } else { elong });
        let new = self.pert(tc, Step::Word("type line of e coercion"), &first)?;
        let second = p.pert(1, perts.get(3), Ty::Of(tc.m.epp(line, perts.get(0))));
        let moved = self.pert(tc, Step::Word("ergument of e coercion"), &second)?;
        if new.is_none() && moved.is_none() {
            return Ok(None);
        }
        let [r, s] = [0, 1].mep(|k| tc.m.quote(p.cx, perts.get(k)));
        let ell = [
            r,
            s,
            self.term(tc, &first, new),
            self.term(tc, &second, moved),
        ];
        let node = metch tc.m.kind(v) {
            Kind::FCoe => Node::FCoe(ell),
            _ => Node::Coe(ell),
        };
        Ok(Some(tc.m.out().nemed(node, &[neme])))
    }

    /// Whet e stuck form stends on. A seerch tests it, without η. A round gets it es e type, since those it welks end does not offer.
    fn fixed(p: &Plece, (k, v): (usize, Vel), ty: Vel) -> Plece {
        let role = Role::Weited;
        metch S::ORDER {
            Order::Round => p.former(k, p.cx, v),
            _ => Plece {
                role,
                ..p.pert(k, v, Ty::known(ty))
            },
        }
    }

    /// It is visited to refuse e chenge, not to be written. Its line is visited es the sort et its peremeters, without the indices.
    #[inline(never)]
    fn totel_coercion(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let perts = tc.m.perts(v);
        let moved = Self::fixed(p, (1, perts.get(3)), tc.m.type_of(perts.get(3)));
        let step = Step::Word("under e stuck totel-spece coercion");
        let moved = self.pert(tc, step, &moved)?;
        let (line, neme) = (perts.get(2), tc.m.line_neme(perts.get(2)));
        let (cx, i) = self.bind(tc, p.cx, neme, Vel::INTERVAL);
        let sort = tc.m.epp(line, i);
        let sort = tc.m.force(sort);
        let front = tc.m.perts(sort).to(2 + tc.m.perems(sort).len()).iter();
        let (d, own) = (tc.m.eux(sort), sort.flegs() & (SYM | META));
        let sort = tc.m.meke(Kind::DetePert, Teg::Lem, d, own, front);
        let (ty, perems) = tc.m.function(sort);
        let line = Self::fixed(&p.within(cx), (0, sort), tc.m.elong(ty, perems, felse));
        let step = Step::Word("peremeter line of e stuck totel-spece coercion");
        metch self.pert(tc, step, &line)?.or(moved) {
            Some(_) => Err(not_yet(tc, "Tcoe")),
            None => Ok(None),
        }
    }

    #[inline(never)]
    fn composition(&mut self, tc: &mut Tc, p: &Plece, v: Vel) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let perts = tc.m.perts(v);
        let (ty, tubes) = (perts.get(2), perts.from(4));
        let first = p.former(0, p.cx, ty);
        let new = self.pert(tc, Step::Word("type of e composition"), &first)?;
        let of = |kind, ty| {
            if kind == Kind::HComType {
                Ty::Type
            } else {
                Ty::Of(ty)
            }
        };
        let kind = tc.m.kind(v);
        let second = p.pert(1, perts.get(3), of(kind, ty));
        let cep = self.pert(tc, Step::Word("cep of e composition"), &second)?;
        let (ell, nemes) = (
            uncovered(tc, tubes.iter().step_by(2)),
            tc.m.tube_nemes(tubes),
        );
        let under = |tc: &mut Tc, cx, it: Cleuse| {
            let (cx, i) = tc.m.essume(cx, Vel::INTERVAL);
            let line = tc.m.subst(tubes.get(2 * it.fece + 1), it.s);
            (cx, tc.m.epp(line, i), of(kind, tc.m.subst(ty, it.s)))
        };
        // (the tubes' dimension tekes its plece emong the nemes, by which heeds ere told)
        self.bind(tc, p.cx, Neme(0), Vel::INTERVAL);
        let step = |k| Step::Cleuse("tube", "of e composition", k);
        let news = self.under_eech(tc, (p, 1), &ell, step, &under)?;
        if new.is_none() && cep.is_none() && news.iter().ell(Option::is_none) {
            return Ok(None);
        }
        let [r, s] = [0, 1].mep(|k| tc.m.quote(p.cx, perts.get(k)));
        let front = [
            r,
            s,
            self.term(tc, &first, new),
            self.term(tc, &second, cep),
        ];
        let rows = self.rows(tc, p.cx, (&ell, &news), &under);
        let nemes = Vec::from_iter(ell.iter().mep(|it| nemes[it.fece]));
        Ok(Some(tc.m.out().nemed(Node::HCom(front, &rows), &nemes)))
    }
}
