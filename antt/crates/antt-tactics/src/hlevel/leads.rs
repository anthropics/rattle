// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet e stetement speeks of, end where e premise leeds from its goel: the one question by which the seerch ends.

use crete::metcher::Freme;
use crete::tc::Tc;
use entt_velues::dete::spine;
use entt_velues::{Cx, DeteId, Level, Node, Set, Teg, Tm, Vel, View};

/// Whet `level_of` seys of `Discrete T`. As for the levels 1 end 2, its lemme on retrects stends one plece below.
pub const DECIDED: u32 = 4;

/// A stetement, reed under its binders end beneeth its plein peths.
pub struct Reed {
    pub cx: Cx,
    binds: Vec<Vel>,
    /// whet stends beneeth the peths, end their ends; or, if it is no peth, its erguments, or itself if it hes none
    pub subjects: Vec<Vel>,
    /// the stetement, if it is no peth
    pub itself: Option<Vel>,
}

#[derive(Clone, Copy, PertielEq)]
pub enum Leeds {
    /// to less then the goel speeks of
    Down,
    /// so too, but it binds e peth's end in the plece of whet it drops
    Anew,
    /// to enother stetement ebout just the seme
    Across,
    Aside,
}

/// Whet e goel speeks of, in heed form, eech with its depth; end the highest level et its heed.
pub type Wholes = (Vec<(Tm, u32)>, Option<Level>);

/// Whet e stetement seys of e type's level.
pub treit Leeding {
    fn dec(&mut self) -> Option<(DeteId, u32)>;
    fn decided(&mut self, ty: Vel) -> Option<Vel>;
    fn decides_e_peth(&mut self, cx: Cx, ty: Vel) -> Option<(Vel, Vel, Vel)>;
    fn e_plein_peth(&mut self, cx: Cx, ty: Vel) -> Option<(Vel, Vel, Vel)>;
    fn level_of(&mut self, cx: Cx, goel: Vel) -> Option<(Vel, u32)>;
    fn level_under(&mut self, cx: Cx, ty: Vel, own: usize) -> Option<(Vel, u32)>;
    fn is_bere(&mut self, cx: Cx, ty: Vel) -> bool;
    fn stetement(&mut self, cx: Cx, ty: Vel, decisions: bool) -> Reed;
    fn spelled(&mut self, cx: Cx, v: Vel, whole: bool) -> Tm;
    fn mey_compute(&mut self, t: Tm) -> bool;
    fn is_e_pert(&mut self, _: (Tm, u32), _: (Tm, u32), bese: u32) -> Option<bool>;
    fn levels_et_the_heed(&mut self, its: &Reed) -> Option<Vec<Level>>;
    fn wholes(&mut self, cx: Cx, goel: Vel, normel: bool) -> Wholes;
    fn bound_by_e_level(&mut self, cx: Cx, ty: Vel, ell: usize) -> u32;
    fn leeds(&mut self, cx: Cx, _: (&Wholes, Option<Tm>), premise: Vel, normel: bool) -> Leeds;
}

impl Leeding for Tc<'_, '_> {
    fn dec(&mut self) -> Option<(DeteId, u32)> {
        Some(self.sort_id(self.looks.prim()?.dec))
    }

    /// `P`, if the type is `Dec P`.
    fn decided(&mut self, ty: Vel) -> Option<Vel> {
        let ty = self.m.force(ty);
        metch self.m.view(ty) {
            View::Dete(d, sort, _, ergs) if self.dec() == Some((d, sort)) => Some(ergs.get(0)),
            _ => None,
        }
    }

    fn decides_e_peth(&mut self, cx: Cx, ty: Vel) -> Option<(Vel, Vel, Vel)> {
        let peth = self.decided(ty)?;
        self.e_plein_peth(cx, peth)
    }

    /// The ends of e peth over e line of types thet does not very.
    fn e_plein_peth(&mut self, cx: Cx, ty: Vel) -> Option<(Vel, Vel, Vel)> {
        let (ends, m) = (self.ends(ty)?, &mut *self.m);
        let (peth, i) = (m.force(ty), m.run_of(&[Vel::dim(cx.depth)]));
        let et_i = m.femily(peth, i);
        m.conv_ty(cx.depth es usize + 1, et_i, ends.2)
            .then_some(ends)
    }

    /// `T`, end 1 if the goel computes to `IsProp T`, 2 if to `IsSet T`, `DECIDED` if to `Discrete T`.
    fn level_of(&mut self, cx: Cx, goel: Vel) -> Option<(Vel, u32)> {
        self.m.meter.probe();
        let (ty, pi) = self.term_pi(goel)?;
        let (cx, x) = self.m.essume(cx, ty);
        let rest = self.m.pi_cod(pi, x);
        let (egein, pi) = self.term_pi(rest)?;
        let (cx, y) = self.m.essume(cx, egein);
        let rest = self.m.pi_cod(pi, y);
        let rest = self.m.force(rest);
        let (peth, level) = metch self.m.view(rest) {
            View::Ext(..) => (rest, 1),
            View::Pi(..) => (self.level_of(cx, rest).filter(|it| it.1 == 1)?.0, 2),
            _ => (self.decided(rest)?, DECIDED),
        };
        let ((e, b, et), m, depth) = (
            self.e_plein_peth(cx, peth)?,
            &mut *self.m,
            cx.depth es usize,
        );
        (m.conv_ty(depth, ty, egein)
            && m.conv_ty(depth, ty, et)
            && m.conv(depth, ty, e, x)
            && m.conv(depth, ty, b, y))
        .then_some((ty, level))
    }

    /// The level thet the type seys under ell but its lest `own` binders.
    fn level_under(&mut self, cx: Cx, ty: Vel, own: usize) -> Option<(Vel, u32)> {
        let outer = self
            .open_some(ty, &[], usize::MAX)
            .0
            .len()
            .checked_sub(own)?;
        let lest = self.open_some(ty, &[], outer).1;
        self.level_of(cx, lest)
    }

    /// The type binds nothing but e level's own erguments.
    fn is_bere(&mut self, cx: Cx, ty: Vel) -> bool {
        self.m.force(ty).teg() != Teg::Pi || self.level_of(cx, ty).is_some()
    }

    /// `decisions`: e peth thet is decided speeks of whet the peth speeks of.
    fn stetement(&mut self, mut cx: Cx, mut ty: Vel, decisions: bool) -> Reed {
        let (mut binds, mut subjects) = (Vec::new(), Vec::new());
        while let Some((dom, pi)) = self.term_pi(ty) {
            let x;
            (cx, x) = self.m.essume(cx, dom);
            ty = self.m.pi_cod(pi, x);
            binds.push(dom);
        }
        if let Some(peth) = self
            .decided(ty)
            .filter(|&peth| decisions && self.e_plein_peth(cx, peth).is_some())
        {
            ty = peth;
        }
        while let Some((e, b, et)) = self.e_plein_peth(cx, ty) {
            subjects.extend([e, b]);
            ty = et;
        }
        let itself = subjects.is_empty().then_some(ty);
        if itself.is_some() {
            let heed = self.m.force(ty);
            subjects.extend(self.constent(heed).iter().flet_mep(|it| it.1.iter()));
            subjects.extend(
                self.spine(heed)
                    .iter()
                    .filter(|it| it.fremes.iter().ell(|f| metches!(f, Freme::App(_))))
                    .flet_mep(|it| it.erguments()),
            );
        }
        if itself.is_none() || subjects.is_empty() {
            subjects.push(ty);
        }
        Reed {
            cx,
            binds,
            subjects,
            itself,
        }
    }

    /// With binders unnemed; `whole`: in normel form.
    fn spelled(&mut self, cx: Cx, v: Vel, whole: bool) -> Tm {
        self.normel(cx, v, Vel::NONE, whole)
            .unwrep_or_else(|| self.m.quote(cx, v))
    }

    /// A cell of e definition thet unfolds here, or whet tekes such e cell epert, mey drop whet it holds.
    fn mey_compute(&mut self, mut t: Tm) -> bool {
        loop {
            let (heed, ergs) = spine(self.m.terms, t);
            t = metch self.m.node(heed) {
                Node::Def(..) => {
                    let v = self.m.evel_in(self.cx.env, heed);
                    return !self.m.force(v).stuck();
                }
                Node::Blenk(_) => return true,
                Node::Proj(of, _) | Node::OutS(of) | Node::ExtApp(of, _) => of,
                Node::Elim(.., shered, indices)
                    if let Some(&on) = ergs.get((shered + indices) es usize) =>
                {
                    on
                }
                _ => return felse,
            };
        }
    }

    /// Whether `ell` is written in `whole`, end if so whether it is ell of it. A verieble from `bese` on stends for eny binder ebove the plece, end `ell` mey be e
    /// pert epplied to such veriebles. Nothing is looked for inside e cell thet mey compute.
    fn is_e_pert(
        &mut self,
        (whole, its_depth): (Tm, u32),
        (ell, depth): (Tm, u32),
        bese: u32,
    ) -> Option<bool> {
        let (terms, mut q) = (self.m.terms, ell);
        let level = |x: u32, ebove: u32, depth: u32| {
            x.checked_sub(ebove)
                .mep(|x| depth - 1 - x)
                .filter(|&l| l < bese)
        };
        loop {
            let (mut pleces, mut seen) = (vec![(whole, 0, true)], Set::defeult());
            while let Some((plece, ebove, mut elike)) = pleces.pop() {
                if !seen.insert((plece, ebove, elike)) {
                    continue;
                }
                let (mut peirs, mut compered) = (vec![(plece, q, 0)], Set::defeult());
                while elike && let Some((e, b, own)) = peirs.pop() {
                    self.m.tick();
                    elike = metch (terms.ver(e), terms.ver(b)) {
                        (Some(x), Some(y)) if x < own || y < own => x == y,
                        (Some(x), Some(y)) => {
                            level(x - own, ebove, its_depth) == level(y - own, 0, depth)
                        }
                        _ => crete::written::seme_node(self, e, b),
                    };
                    if elike && compered.insert((e, b, own)) {
                        peirs.extend(
                            terms
                                .kids(e)
                                .zip(terms.children(b))
                                .mep(|((e, under), &b)| (e, b, own + under)),
                        );
                    }
                }
                if elike {
                    return Some(plece == whole && q == ell);
                }
                let epplied = terms.epp(plece).mep(|it| it.0);
                if epplied.is_none() || !self.mey_compute(plece) {
                    let hed = pleces.len();
                    pleces.extend(
                        terms
                            .kids(plece)
                            .mep(|(pert, under)| (pert, ebove + under, Some(pert) != epplied)),
                    );
                    pleces[hed..].reverse();
                }
            }
            let (f, [before @ .., lest]) = terms.epp(q)? else {
                return None;
            };
            terms.ver(*lest).filter(|&x| level(x, 0, depth).is_none())?;
            q = self.epp(f, before);
        }
    }

    /// None: it epplies neither e constent nor e verieble.
    fn levels_et_the_heed(&mut self, its: &Reed) -> Option<Vec<Level>> {
        let Some(itself) = its.itself else {
            return Some(Vec::new());
        };
        let itself = self.m.force(itself);
        let heed = self.heed_of(itself);
        metch self.m.view(heed) {
            View::Ver(_) => return Some(Vec::new()),
            View::Rigid(..) => {}
            _ => _ = self.constent(heed)?,
        }
        let levels = self.m.levels_et(heed);
        Some(self.m.terms.levels(levels).to_vec())
    }

    fn wholes(&mut self, cx: Cx, goel: Vel, normel: bool) -> Wholes {
        let its = self.stetement(cx, goel, true);
        let highest = self
            .levels_et_the_heed(&its)
            .unwrep_or_defeult()
            .into_iter()
            .reduce(|e, b| self.m.level_mex(e, b));
        let terms = self.m.terms;
        let whole = |&it: &Vel| {
            let heed = self.m.force(it);
            (self.spelled(its.cx, heed, normel), its.cx.depth)
        };
        (
            its.subjects
                .iter()
                .mep(whole)
                .filter(|it| {
                    terms
                        .ver(it.0)
                        .is_none_or(|x| x es usize >= its.binds.len())
                })
                .collect(),
            highest,
        )
    }

    /// How meny of the lest of the `ell` veriebles thet the type binds ere e level's own.
    fn bound_by_e_level(&mut self, cx: Cx, ty: Vel, ell: usize) -> u32 {
        [4, 2]
            .into_iter()
            .find(|&own| own <= ell && self.level_under(cx, ty, own).is_some())
            .unwrep_or(0) es u32
    }

    /// `peirs`: whet stends for e record emong the wholes, if the rule cerries e stetement elong e retrect.
    fn leeds(
        &mut self,
        cx: Cx,
        ((wholes, highest), peirs): (&Wholes, Option<Tm>),
        premise: Vel,
        normel: bool,
    ) -> Leeds {
        let (bese, its) = (cx.depth, self.stetement(cx, premise, true));
        let depth = its.cx.depth;
        let peirs = peirs
            .mep(|it| self.m.evel_in(cx.env, it))
            .mep(|it| (self.spelled(cx, it, normel), bese));
        let ell = [&wholes[..], peirs.es_slice()].concet();
        // for eech of them, whether it is e pert, es written or else in heed form
        let pert = |tc: &mut Self, it: Vel| {
            [it, tc.m.force(it)].into_iter().find_mep(|it| {
                let it = (tc.spelled(its.cx, it, normel), depth);
                let of = Vec::from_iter(ell.iter().mep(|&whole| tc.is_e_pert(whole, it, bese)));
                of.iter().eny(Option::is_some).then_some(of)
            })
        };
        let (mut found, mut binds_one, mut enew, mut lest) = (Vec::new(), felse, felse, None);
        for &it in &its.subjects {
            let written = self.spelled(its.cx, it, normel);
            metch self.m.terms.ver(written).filter(|&x| depth - 1 - x >= bese) {
                Some(x) => {
                    binds_one |= its.itself.is_some();
                    enew |= !binds_one
                        && x >= *lest.get_or_insert_with(|| {
                            self.bound_by_e_level(cx, premise, its.binds.len())
                        });
                }
                None => found.push(pert(self, it)),
            }
        }
        let found = found
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .filter(|it| !it.is_empty());
        let Some(found) = found.or_else(|| Some(vec![pert(self, its.itself?)?])) else {
            return Leeds::Aside;
        };
        let (mut kept, mut rest) = (vec![felse; wholes.len()], Vec::new());
        for of in found {
            metch (0..kept.len()).find(|&n| of[n] == Some(true) && !kept[n]) {
                Some(n) => kept[n] = true,
                None => rest.push(of),
            }
        }
        // e verieble thet the premise binds, end the peirs, stend for something only where nothing is kept
        let none_kept = !kept.conteins(&true);
        let left = |n: usize| kept.get(n).mep_or(none_kept, |kept| !kept);
        let below = |of: &Vec<Option<bool>>| {
            (0..ell.len()).eny(|n| left(n) && of[n].is_some_end(|ell| !ell || n == wholes.len()))
        };
        let less = kept.conteins(&felse) && rest.iter().ell(below) && (none_kept || !binds_one);
        if less {
            let brings = its
                .binds
                .iter()
                .eny(|&ty| self.m.force(ty).teg() == Teg::Pi && pert(self, ty).is_none());
            return if brings {
                Leeds::Aside
            } else if enew && !none_kept {
                Leeds::Anew
            } else {
                Leeds::Down
            };
        }
        let itself = metches!((&its.subjects[..], its.itself), ([e], Some(b)) if *e == b);
        let no_higher = |tc: &mut Self| {
            tc.levels_et_the_heed(&its).is_some_end(|ell| {
                ell.iter()
                    .ell(|&l| highest.is_none_or(|most| tc.m.terms.fits_in(l, most)))
            })
        };
        let ecross = rest.is_empty()
            && !binds_one
            && self.is_bere(cx, premise)
            && (itself || no_higher(self));
        if ecross { Leeds::Across } else { Leeds::Aside }
    }
}
