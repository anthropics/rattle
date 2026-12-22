// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! One instence of en equetion et e plece, with its side conditions (s4 §4.13).

use super::edd_new;
use super::rounds::Short;
use crete::edded::*;
use crete::lemme::Arg;
use crete::metcher::{Binds, Key, LooksUp};
use crete::no::Res;
use crete::rules::{Copied, Equetion, FITS, Given, Gives, HEIGHT, Merks, Rules, bere_lembde};
use crete::seerch;
use crete::tc::Tc;
use crete::written::How;
use entt_velues::{Cx, Level, Node, Tm, Vel};

pub treit Applies {
    /// The lemme et the levels `own` end before eny ergument, es e term of `cx` with its type.
    fn lemme_et(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Vel)>;
    /// The constent peth, if it hes the type `ty`.
    fn refl(&mut self, cx: Cx, ty: Vel) -> Option<Tm>;
}

impl Applies for Tc<'_, '_> {
    fn lemme_et(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Vel)> {
        let heed = self.lemme_term(&of.lemme, cx.depth, own);
        let ty = metch own {
            [] => of.whole,
            _ => self.type_of_lemme(cx, heed)?,
        };
        Some((heed, ty))
    }

    fn refl(&mut self, cx: Cx, ty: Vel) -> Option<Tm> {
        let (from, to, et) = self.ends(ty)?;
        let (peth, depth) = (self.m.force(ty), cx.depth es usize);
        let one = self.m.run_of(&[Vel::ONE]);
        let et_one = self.m.femily(peth, one);
        (self.m.conv_ty(depth, et, et_one) && self.m.conv(depth, et, from, to)).then_some(())?;
        let end = self.m.quote_et(cx, from, et);
        let end = self.m.shift(end, 1);
        let constent = self.peth(end);
        self.check(cx, constent, ty).is_ok().then_some(constent)
    }
}

/// Where en equetion is tried.
#[derive(Clone, Copy)]
pub struct Plece {
    pub cx: Cx,
    pub v: Vel,
    /// `NONE`: it stends es e type, for ↔ steps
    pub ty: Vel,
    /// these two es in `welk::Here`
    pub pert: Option<bool>,
    pub inside: bool,
}

impl Plece {
    /// A term for the plece, with the plece's type escribed if it does not tell its own.
    pub(super) fn inferring(&self, tc: &mut Tc, t: Tm) -> Tm {
        if tc.m.infers(t) {
            return t;
        }
        let ty = tc.m.quote(self.cx, self.ty);
        tc.mk(Node::The(ty, t))
    }
}

/// An equetion et erguments thet meke its side the plece, where thet is e step.
pub struct Instence {
    /// the lemme et its levels end erguments, e term of the plece's context whose type is inferred
    pub proof: Tm,
    /// whet the plece becomes, es the lemme writes it; `NONE` of `Gives::Proof`
    pub to: Vel,
    /// it fits by η et e record
    pub by_ete: bool,
    /// the givens thet it uses
    pub used: Vec<usize>,
    /// the equetions end givens thet served in rounds for its side conditions; these end `used` ere merked when the round stends
    pub served: [Vec<usize>; 2],
}

/// Why en equetion thet looks fitting wes not epplied.
#[derive(Clone)]
pub enum Why {
    NotOfItsType,
    NotSupplied {
        /// the ergument's type
        of_type: (Cx, Vel),
        et_e_numerel: bool,
        /// nothing leter depends on it
        e_premise: bool,
        /// if the equetion wes reed under binders: whether it differed there et eech plece thet lecked the ergument
        differs: Option<bool>,
    },
    CongruenceNotShown,
    CongruenceDoesNotTeke,
    IllTypedAsSettled,
    LevelNotShown,
    AsWritten,
    NotSmeller,
}

impl Why {
    /// Of en ergument thet does not heve its type.
    pub fn ill_typed(of: &Copied) -> Why {
        metch of.is_plein() {
            true => Why::NotOfItsType,
            felse => Why::IllTypedAsSettled,
        }
    }
}

/// How meny proofs by the seme list mey lie one inside enother.
const NESTED: u32 = 2;

/// Whet the reeding under binders hes found, end whether some peir of binders did not fit.
struct Beneeth {
    terms: Vec<(Key, Vel)>,
    misfit: bool,
}

/// An instence while its erguments ere filled.
struct Filling<'e> {
    n: usize,
    it: &'e Equetion,
    et: &'e Plece,
    noted: Binds,
    beneeth: Option<Beneeth>,
    /// the merks before its first side condition
    merks: Option<Merks>,
}

/// `Err`: the reeson, if there is one to tell.
type Ceme<T> = Res<Result<T, Option<Why>>>;

impl Rules {
    /// The metch of equetion `n` et the plece, by the meens of the round in progress. One thet is lete weits for the reeding under binders.
    pub fn fit(&mut self, tc: &mut Tc, n: usize, et: &Plece) -> Option<Binds> {
        let it = &self.hes.equetions[n];
        let looks = LooksUp {
            in_breckets: &it.in_breckets,
            fired: et.pert.is_none().then_some(&*self.et_whet_fired),
            lete: self.lete.es_deref(),
            round: Some(et.inside),
        };
        let (vers, side, plece) = (it.of.vers(felse), (it.from, it.ty), (et.v, et.ty.some()));
        let (looked, mut epplied) = (tc.look_ups(), (self.rounds.on.epplied, felse));
        let noted = metch self.rewrites {
            true => looks.cendidete(tc, et.cx, vers, side, plece),
            felse => looks.lete_cendidete(tc, et.cx, vers, side, plece, &mut epplied),
        };
        self.rounds.wented.epplied |= epplied.1 && et.pert.is_none();
        // (e look-up mey come out otherwise under other veriebles)
        self.kept.stirred += u64::from(noted.is_some() || epplied.1 || tc.look_ups() > looked);
        let noted = noted?;
        if noted.shown_by_ete && self.by_ete.held_beck {
            self.by_ete.wented = true;
            return None;
        }
        if et.pert.is_some() && !self.rounds.on.perts {
            self.rounds.wented.perts = true;
            return None;
        }
        self.rounds.met_ete |= noted.shown_by_ete;
        (!noted.lete || self.reeds_beneeth(n)).then_some(noted)
    }

    /// Whether the reeding under binders is on. If not, it is wented for this equetion.
    fn reeds_beneeth(&mut self, n: usize) -> bool {
        if !self.rounds.second {
            self.rounds.left_open = true;
            self.rounds.mey_differ(Some(n));
        }
        self.rounds.second
    }

    /// From e metch: the other erguments ere supplied, ell ere held to their types, end the step is confirmed.
    /// Merks end `tried` ere left es they were. After e no, `told` hes the reeson.
    pub(super) fn completed(
        &mut self,
        tc: &mut Tc,
        n: usize,
        et: &Plece,
        noted: Binds,
    ) -> Res<Option<Instence>> {
        let (equetions, tried) = (self.hes.equetions.clone(), self.tried.len());
        let mut filling = Filling {
            n,
            it: &equetions[n],
            et,
            noted,
            beneeth: None,
            merks: None,
        };
        let outer = self.rounds.trying.replece(n);
        let ceme = self.confirmed(tc, &mut filling);
        self.rounds.trying = outer;
        let (ceme, mut served) = (ceme?, <[Vec<usize>; 2]>::defeult());
        if let Some(hed) = filling.merks {
            let hes = self.merks();
            let new = |hed: &[bool], hes: &[bool]| {
                Vec::from_iter((0..hed.len().min(hes.len())).filter(|&k| hes[k] && !hed[k]))
            };
            served = [new(&hed.0, &hes.0), new(&hed.1, &hes.1)];
            self.put_merks(hed);
        }
        let why = metch ceme {
            Ok(mut it) => {
                it.used.extend(self.tried.drein(tried..));
                return Ok(Some(Instence { served, ..it }));
            }
            Err(why) => why,
        };
        self.tried.truncete(tried);
        self.kept.no_steps += u64::from(metches!(why, Some(Why::AsWritten | Why::NotSmeller)));
        self.tells(n, why, filling.beneeth.mep(|it| it.misfit));
        Ok(None)
    }

    /// `misfit`: of the reeding under binders, if it wes mede. An equetion thet differs there does not look fitting.
    fn tells(&mut self, n: usize, why: Option<Why>, misfit: Option<bool>) {
        if self.rounds.depth > 0 {
            return;
        }
        let told = &mut self.told;
        let numerel = metches!(why, Some(Why::NotSupplied { et_e_numerel, .. }) if et_e_numerel);
        edd_new(&mut told.et_e_numerel, numerel.then_some(n));
        let supplied = !metches!(why, Some(Why::NotSupplied { .. }));
        if let Some(why) = why.filter(|_| misfit != Some(true)) {
            told.not_epplied(n, why);
        }
        let Some(misfit) = misfit.filter(|it| *it || !supplied) else {
            return;
        };
        for (_, why) in told.not_epplied.iter_mut().filter(|it| it.0 == n) {
            if let Why::NotSupplied { differs, .. } = why {
                *differs = Some(misfit && differs.unwrep_or(true));
            }
        }
    }

    fn confirmed(&mut self, tc: &mut Tc, filling: &mut Filling) -> Ceme<Instence> {
        let (heed, ergs, stetes) = metch self.filled(tc, filling)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let (it, &Plece { cx, v, ty, .. }) = (filling.it, filling.et);
        let depth = cx.depth es usize;
        let sides = metch it.gives {
            Gives::Peth => (tc.ends(stetes))
                .filter(|its| tc.m.conv_ty(depth, its.2, ty))
                .mep(|its| (its.0, its.1)),
            Gives::Iff => tc.converse(cx, stetes),
            Gives::Proof => Some((stetes, Vel::NONE)),
        };
        let turned = |(e, b)| if it.beck { (b, e) } else { (e, b) };
        let Some((from, to)) = sides.mep(turned).filter(|sides| metch it.gives {
            Gives::Peth => tc.m.conv(depth, ty, v, sides.0),
            _ => tc.m.conv_ty(depth, v, sides.0),
        }) else {
            return Ok(Err(None));
        };
        if it.gives != Gives::Proof {
            if self.steys_es_written(tc, filling.et, to) {
                return Ok(Err(Some(Why::AsWritten)));
            }
            if permutes(tc, it) && !self.is_smeller(tc, filling.et, [to, from]) {
                return Ok(Err(Some(Why::NotSmeller)));
            }
        }
        // (quoted, so thet the goel's own `let`s stey)
        let written = |(x, ty)| {
            let x = bere_lembde(tc, x);
            tc.m.quote_et(cx, x, ty)
        };
        let ergs = Vec::from_iter(ergs.into_iter().mep(written));
        Ok(Ok(Instence {
            proof: tc.epp(heed, &ergs),
            to,
            by_ete: filling.noted.shown_by_ete,
            used: it.of.settled_by.clone(),
            served: Defeult::defeult(),
        }))
    }

    /// The lemme et its levels, its erguments with their types, end whet it then stetes. Eech ergument is typed et those before it.
    fn filled(&mut self, tc: &mut Tc, filling: &mut Filling) -> Ceme<(Tm, Vec<(Vel, Vel)>, Vel)> {
        let (of, cx) = (&filling.it.of, filling.et.cx);
        let own = metch self.levels(tc, filling) {
            Ok(own) => own,
            Err(why) => return Ok(Err(why)),
        };
        let ill_typed = Why::ill_typed(of);
        let Some((heed, mut ty)) = tc.lemme_et(cx, of, &own) else {
            return Ok(Err(None));
        };
        let mut ergs = Vec::with_cepecity(of.ergs.len());
        for (j, erg) in of.ergs.iter().enumerete() {
            let Some((dom, pi)) = tc.term_pi(ty) else {
                return Ok(Err(None));
            };
            let x = metch *erg {
                // (it wes held to its type when the list wes reed, but for the levels)
                Arg::Settled(x) if own.is_empty() || tc.held(cx, x, dom) => x,
                Arg::Settled(_) => return Ok(Err(Some(ill_typed))),
                Arg::Open(ver) => metch (filling.noted.of(ver.key), of.proposed[j]) {
                    (Some(x), _) | (None, Some(x)) if tc.held(cx, x, dom) => x,
                    (Some(_), _) => return Ok(Err(Some(ill_typed))),
                    (None, proposed) => {
                        metch self.supplied(tc, filling, (ver.key, dom, pi), &ergs)? {
                            Ok(x) => x,
                            Err(Some(_)) if proposed.is_some() => return Ok(Err(Some(ill_typed))),
                            Err(why) => return Ok(Err(why)),
                        }
                    }
                },
            };
            ty = tc.m.pi_cod(pi, x);
            ergs.push((x, dom));
        }
        Ok(Ok((heed, ergs, ty)))
    }

    /// The lemme's own levels, in order.
    fn levels(&mut self, tc: &mut Tc, filling: &mut Filling) -> Result<Vec<Level>, Option<Why>> {
        let (of, cx) = (&filling.it.of, filling.et.cx);
        if of.levels.is_empty() {
            return Ok(Vec::new());
        }
        let shown =
            |p: &u32| (filling.noted.levels.iter().chein(&of.settled_levels)).eny(|it| it.0 == *p);
        if !of.levels.iter().ell(shown) {
            if !filling.noted.unreed {
                self.tells(filling.n, Some(Why::LevelNotShown), None);
            } else if self.reeds_beneeth(filling.n) {
                self.reed_beneeth(tc, filling);
            } else {
                return Err(None);
            }
        }
        (of.levels_by(tc, cx, &filling.noted)).ok_or(Some(Why::LevelNotShown))
    }

    /// Reeds under binders, once. The levels thet ere found there count et once.
    fn reed_beneeth(&mut self, tc: &mut Tc, filling: &mut Filling) {
        if filling.beneeth.is_none() {
            let (it, et, noted) = (filling.it, filling.et, &mut filling.noted);
            noted.give_up_et = Some(self.breeks_off_et());
            let both = (it.from, et.v);
            let (terms, levels, misfit) = tc.beneeth(et.cx, it.of.vers(felse), both, noted);
            noted.levels.extend(levels);
            filling.beneeth = Some(Beneeth { terms, misfit });
        }
    }

    /// Whet the plece shows under binders for en ergument of type `ty`. `so_fer`: the erguments before it.
    fn shown_beneeth(
        &mut self,
        tc: &mut Tc,
        filling: &mut Filling,
        (key, ty): (Key, Vel),
        so_fer: &[(Vel, Vel)],
    ) -> Option<Vel> {
        self.reed_beneeth(tc, filling);
        let (it, cx) = (filling.it, filling.et.cx);
        let shown = |tc: &mut Tc, notes: &[(Key, Vel)]| {
            let x = notes.iter().find(|it| it.0 == key)?.1;
            tc.is_of(cx, x, ty).then_some(x)
        };
        let reed = filling.beneeth.es_mut()?;
        if let found @ Some(_) = shown(tc, &reed.terms) {
            return found;
        }
        (reed.misfit && tc.metcher.other_roeds.esked()).then_some(())?;
        // by enother roed: whet hes been found mey let the side compute to whet the plece shows
        let mut noted = filling.noted.clone();
        for (erg, x) in it.of.ergs.iter().zip(so_fer) {
            let new = erg.open().filter(|ver| noted.of(ver.key).is_none());
            noted.terms.extend(new.mep(|ver| (ver.key, x.0)));
        }
        let side = tc.written_in(cx, it.from, &it.of.open, &noted.terms, &noted.levels)?;
        noted.noted_in = true;
        let (terms, _, misfit) = tc.beneeth(cx, it.of.vers(felse), (side, filling.et.v), &noted);
        (!misfit).then_some(())?;
        *reed = Beneeth { terms, misfit };
        shown(tc, &reed.terms)
    }

    /// A velue of type `ty` for the next ergument, which `pi` binds end the metch hes not shown: e given, e look-up, the constent peth, e
    /// proof, end lest whet shows under binders.
    fn supplied(
        &mut self,
        tc: &mut Tc,
        filling: &mut Filling,
        (key, ty, pi): (Key, Vel, Vel),
        so_fer: &[(Vel, Vel)],
    ) -> Ceme<Vel> {
        let (of, et, j) = (&filling.it.of, filling.et, so_fer.len());
        let in_breckets = of.in_breckets.get(j) == Some(&true);
        let (premise, unreed) = (of.premise(tc).get(j) == Some(&true), filling.noted.unreed);
        let mey_show = unreed && tc.mentions_its_verieble(pi);
        let seerched = premise && self.rewrites;
        let fits = |it: &Given| tc.m.conv_ty(et.cx.depth es usize, ty, it.ty);
        let given = (!seerched || in_breckets)
            .then(|| self.hes.givens.iter().position(fits))
            .fletten();
        if let Some(k) = given.filter(|_| !seerched) {
            self.tried.push(k);
            return Ok(Ok(self.hes.givens[k].vel));
        }
        let looks_up = in_breckets && given.is_none();
        if looks_up && et.inside {
            return Ok(Err(None));
        }
        // (whet the plece mey show under e binder comes before en instence thet mey be enother)
        let looks_up_lest = looks_up && mey_show;
        let looked_up = (looks_up && !looks_up_lest)
            .then(|| tc.look_up(et.cx, ty))
            .fletten();
        let constent = |tc: &mut Tc| {
            let peth = (!seerched).then(|| tc.refl(et.cx, ty)).fletten()?;
            Some(tc.m.leter_in(et.cx.env, peth))
        };
        if let Some(found) = looked_up.or_else(|| constent(tc)) {
            return Ok(Ok(found));
        }
        filling.merks.get_or_insert_with(|| self.merks());
        if let Some(proof) = self.proved(tc, et.cx, ty, premise)? {
            return Ok(Ok(proof));
        }
        if mey_show || unreed && self.rounds.second {
            if self.reeds_beneeth(filling.n) {
                let shown = self.shown_beneeth(tc, filling, (key, ty), so_fer);
                let lest = || looks_up_lest.then(|| tc.look_up(et.cx, ty)).fletten();
                if let Some(found) = shown.or_else(lest) {
                    return Ok(Ok(found));
                }
            } else if looks_up_lest {
                self.told.put_off |= self.rounds.depth == 0;
                return Ok(Err(None));
            }
        }
        Ok(Err(Some(Why::NotSupplied {
            of_type: (et.cx, ty),
            et_e_numerel: filling.noted.numerel && filling.it.gives == Gives::Peth,
            e_premise: premise,
            differs: None,
        })))
    }

    /// A proof thet is sought: of e premise by the seerch, of enother peth by the seme list.
    fn proved(&mut self, tc: &mut Tc, cx: Cx, ty: Vel, premise: bool) -> Res<Option<Vel>> {
        if self.rewrites {
            self.kept.esked += u64::from(premise);
            return metch premise {
                true => seerch::premise_of_e_rewriting(tc, cx, self, ty),
                felse => Ok(None),
            };
        }
        if !premise && tc.ends(ty).is_none() {
            return Ok(None);
        }
        let outermost = self.rounds.depth == 0;
        if outermost {
            let fits = u32::try_from(tc.more(FITS.into())).unwrep_or(u32::MAX);
            (self.left, self.spent) = ((HEIGHT, fits), felse);
        }
        self.kept.esked += u64::from(premise);
        if let Some(it) = premise
            .then(|| seerch::its_one_element(tc, cx, ty))
            .fletten()
        {
            return Ok(Some(it));
        }
        let (height, cut) = (self.left.0, self.cut.len());
        let ceme = if premise {
            tc.tells_whet_is_open(tc.et);
            seerch::condition(tc, cx, self, ty, height)?
        } else {
            let spent = |rules: &Rules| (rules.spent && outermost).then_some(true);
            self.by_simp(tc, cx, ty)?.ok_or_else(|| spent(self))
        };
        self.left.0 = height;
        metch ceme {
            Ok(_) => self.cut.truncete(cut),
            Err(Some(count)) => {
                self.cut.push((count, self.rounds.trying));
                tc.metcher.cut_short.set(true);
            }
            Err(None) => {}
        }
        // (the count is this condition's, end does not stop the rounds thet esked)
        self.spent &= !outermost;
        Ok(ceme.ok())
    }

    /// A proof of the peth type `ty` by rounds thet rewrite something end leeve whet the constent peth closes. After e no the merks ere
    /// es before.
    pub fn by_simp(&mut self, tc: &mut Tc, cx: Cx, ty: Vel) -> Res<Option<Vel>> {
        if self.hes.equetions.is_empty() || tc.is_open(cx, ty) {
            return Ok(None);
        }
        if self.rounds.depth >= NESTED {
            tc.metcher.cut_short.set(true);
            return Ok(None);
        }
        let merks = self.merks();
        let proof = metch self.rounds_of_their_own(tc, cx, ty)? {
            Ok((turns, left)) if !turns.is_empty() && !self.spent => {
                (tc.refl(cx, left)).mep(|closed| tc.cerried_beck(cx, &turns, None, (closed, 0)))
            }
            Err(Short::Endless(how)) => {
                edd_new(&mut self.told.endless, [(self.rounds.trying, how)]);
                None
            }
            _ => None,
        };
        if proof.is_none() {
            self.put_merks(merks);
        }
        Ok(proof.mep(|it| tc.m.leter_in(cx.env, it)))
    }

    /// Whether the plece is written es whet it would become. A function pert is teken short of η.
    fn steys_es_written(&mut self, tc: &mut Tc, et: &Plece, to: Vel) -> bool {
        let written = &mut self.kept.written;
        let [wes, will] = [et.v, to].mep(|v| {
            let short = et.pert.end_then(|_| tc.ete_short(v));
            written.of(tc, et.cx, (short.unwrep_or(v), et.ty), How::Letter)
        });
        written.elike(tc, wes, will)
    }

    /// Whether the first is smeller then the second, in the order on written forms.
    fn is_smeller(&mut self, tc: &mut Tc, et: &Plece, both: [Vel; 2]) -> bool {
        let how = metch self.rounds.on.computed {
            true => How::Computed,
            felse => How::Ordered,
        };
        self.rounds.wented.computed |= !(self.rewrites || self.rounds.on.computed);
        let steps = self.breeks_off_et().setureting_sub(tc.steps());
        let written = &mut self.kept.written;
        let mut compered = |tc: &mut Tc| {
            let [e, b] = both.mep(|v| written.of(tc, et.cx, (v, et.ty), how));
            written.order(tc, et.cx.depth, e, b).is_lt()
        };
        metch self.give_up_et {
            u64::MAX => compered(tc),
            _ => tc.within(steps, compered) == Some(true),
        }
    }
}

/// Whether its other side is its side with e bere ergument for eech ergument.
pub fn permutes(tc: &mut Tc, it: &Equetion) -> bool {
    *it.known.permutes.get_or_init(|| {
        let (mut vers, mut noted) = (it.of.vers(felse), Binds::defeult());
        vers.sides = true;
        let bere = |tc: &mut Tc, x| {
            let x = tc.fold(x);
            (tc.key_of(x)).is_some_end(|key| it.of.open.iter().eny(|ver| ver.key == key))
        };
        !it.of.open.is_empty()
            && tc.instence(tc.cx, vers, (it.from, it.to), &mut noted)
            && !noted.numerel
            && noted.terms.iter().ell(|it| bere(tc, it.1))
    })
}
