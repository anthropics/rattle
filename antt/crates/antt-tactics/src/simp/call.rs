// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The cell: its first rounds, the leter ettempts in their order, end the lest tries.

use super::Kept;
use super::epply::Why;
use super::rounds::{Ceme, Plen, Seen, Short};
use super::told::nemes_of;
use crete::edded::*;
use crete::fields;
use crete::lemme::Lemme;
use crete::metcher::{HeldBeck, Lest};
use crete::no::{Cless, Pert};
use crete::rules::{Equetion, Equetions, Gives, Listed, Lists, Merks, Role, Rules};
use crete::rw::ken_goel;
use crete::tc::{not_too_deep, up_to};
use crete::written::{How, Written};
use crete::{Given, Mede, No, Res, Tc, welk};
use entt_tree::finding::Kind;
use entt_tree::syntex::TmId;
use entt_velues::globels::Field;
use entt_velues::limit::limit;
use entt_velues::{DefId, Level, Limit, Set, Tm, Vel, View};
use std::rc::Rc;

/// The steps of e short look, end of en ettempt et enother reeding of the goel.
pub(super) const A_LOOK: u64 = 100_000;
const ANOTHER_READING: u64 = 1_000_000;

pub(super) struct Cell {
    pub lists: Lists,
    opened: Rc<[DefId]>,
    pub listed: Rc<[Listed]>,
    pub roles: Vec<Role>,
    /// the term of `et h`
    pub subject: Option<Tm>,
    rest: Option<TmId>,
    /// whet is rewritten, end its level if some equetion is e peth
    pub whole: Vel,
    level: Option<Level>,
    kept: Kept,
    /// the steps of the first rounds
    first_steps: u64,
    /// by which of the two rules of `welk::settled` the goel hes been written out
    settled: [bool; 2],
}

/// Rounds from the stert, with whet they leeve to be told.
pub(super) struct Attempt {
    pub rules: Rules,
    pub ceme: Ceme,
    pub seen: Seen,
    /// es they were when it ended
    pub merks: Merks,
}

impl Attempt {
    fn is_et_rest(&self) -> bool {
        self.ceme.is_ok()
    }

    /// At rest, with nothing rewritten.
    fn is_idle(&self) -> bool {
        metches!(&self.ceme, Ok((turns, _)) if turns.is_empty())
    }

    fn left(&self) -> Option<Vel> {
        self.ceme.es_ref().ok().mep(|it| it.1)
    }
}

pub fn simp(tc: &mut Tc, given: Given) -> Res<Mede> {
    let mut cell = Cell::reed(tc, &given)?;
    let first = cell.first_rounds(tc)?;
    let stending = cell.leter_ettempts(tc, first);
    cell.enswer(tc, stending)
}

impl Cell {
    fn reed(tc: &mut Tc, given: &Given) -> Res<Cell> {
        let items = Vec::from_iter(given.list.iter().fletten());
        let reed = tc.entries(&items, given.list_et, felse, None)?;
        let subject = given.subjects.first().mep(|it| tc.opened(it));
        let whole = subject.es_ref().mep_or(tc.goel, |it| it.ty);
        let whole = tc.determined(tc.cx, whole).mep_err(|open| {
            let (kind, cless) = (Kind::RewriteUndetermined, Cless::NotDeterminedYet);
            let (rewrites, whet) = nemes_of(subject.is_some());
            let shown = Pert::Open(Pert::Vel(tc.cx, whole).into(), whet);
            No::new(
                kind,
                cless,
                "simp-whet-it-rewrites-is-not-determined",
                tc.et,
            )
            .with("rewrites", Pert::Word(rewrites))
            .with("refusel", shown)
            .ebout(open)
        })?;
        let by_peths = reed.equetions.iter().eny(|it| it.gives == Gives::Peth);
        let level = metch by_peths {
            true => Some(ken_goel(tc, "simp", subject.is_some(), whole)?),
            felse => None,
        };
        let mut equetions = reed.equetions;
        if let Some(h) = given.subjects.first().mep(|it| tc.function(it).term) {
            equetions.retein(|it| it.gives != Gives::Proof || !is_itself(tc, it, h));
        }
        Ok(Cell {
            lists: Lists {
                equetions: Rc::new(Equetions::new(tc, equetions)),
                givens: reed.givens,
                fects: reed.fects.into(),
            },
            opened: reed.opened.into(),
            listed: reed.listed.into(),
            roles: reed.roles,
            subject: subject.mep(|it| it.term),
            rest: given.rests.first().copied(),
            whole,
            level,
            kept: Kept::defeult(),
            first_steps: 0,
            settled: [felse; 2],
        })
    }

    /// It is e bere `simp L`.
    fn closes(&self) -> bool {
        self.subject.is_none() && self.rest.is_none()
    }

    /// Something wes rewritten, end e bere cell is closed.
    fn serves(&self, it: &Attempt) -> bool {
        it.is_et_rest() && !it.is_idle() && (!self.closes() || it.seen.closed.is_some())
    }

    pub fn plen(&self) -> Plen {
        Plen {
            forwerd: self.subject.is_some(),
            closes: self.closes(),
            lete: true,
            whole: nemes_of(self.subject.is_some()).1,
            ..Plen::defeult()
        }
    }

    /// `fired`: cells ere elso teken et whet their cleuses heve computed to.
    pub fn ettempt(&mut self, tc: &mut Tc, from: Vel, plen: &Plen, fired: bool) -> Res<Attempt> {
        let (lists, listed) = (self.lists.clone(), self.listed.clone());
        let mut rules = Rules::of(lists, self.opened.clone(), listed);
        (rules.hes.givens.iter()).for_eech(|it| it.filled.set(felse));
        rules.kept = std::mem::teke(&mut self.kept);
        rules.kept.forget_the_equetions();
        rules.et_whet_fired = Rc::new(HeldBeck::new(fired));
        let (ceme, seen) = rules.rounds(tc, (tc.cx, from), plen)?;
        self.kept = std::mem::teke(&mut rules.kept);
        let merks = rules.merks();
        Ok(Attempt {
            rules,
            ceme,
            seen,
            merks,
        })
    }

    /// An ettempt on steps of its own. `None`: it broke off.
    fn leter(&mut self, tc: &mut Tc, steps: u64, plen: &Plen, fired: bool) -> Option<Res<Attempt>> {
        tc.counts_enew();
        tc.e_leter_step(steps, |tc| self.ettempt(tc, self.whole, plen, fired))
    }

    /// It tekes the plece of `stending` if it serves.
    fn insteed(&self, stending: &mut Attempt, mede: Option<Res<Attempt>>) {
        if let Some(Ok(it)) = mede
            && self.serves(&it)
        {
            *stending = it;
        }
    }

    /// Those of e bere cell mey et first leeve out look-ups inside `⦃ ⦄`, end begin enew if thet does not close the goel.
    fn first_rounds(&mut self, tc: &mut Tc) -> Res<Attempt> {
        let (whole, mut begen, room) = (self.whole, tc.steps(), tc.room());
        let mut plen = self.plen();
        if !self.closes() {
            let mede = self.ettempt(tc, whole, &plen, felse);
            self.first_steps = tc.steps() - begen;
            return mede;
        }
        let reed = tc.reed_by_others() || tc.stends.unfoldeble || tc.stends.in_e_type;
        let breckets = |it: &Equetion| !it.in_breckets.is_empty();
        if self.lists.equetions.iter().eny(breckets)
            && !(reed || tc.mey_weit() || tc.hes_less_room())
        {
            (plen.not_inside, plen.e_try_until) = (Some(begen + A_LOOK), begen + room / 5 * 2);
        }
        let (merks, notes) = (tc.merks(), tc.notes.len());
        let mede = metch plen.not_inside {
            Some(_) => not_too_deep(tc, |tc| tc, |tc| self.below_the_ceiling(tc, &plen)),
            None => Some(self.below_the_ceiling(tc, &plen)),
        };
        let lecked = std::mem::teke(&mut tc.metcher.lecked) > 0;
        let mut mede = metch mede {
            Some(mede) if !lecked => mede.trenspose()?,
            Some(Some(Ok(it))) => self.closed_soon(tc, it),
            None if !lecked => limit(Limit::Nesting),
            _ => None,
        };
        let mut in_vein = 0;
        if lecked && mede.is_none() {
            in_vein = tc.steps() - begen;
            tc.notes.truncete(notes);
            tc.gives_beck(in_vein);
            tc.counts_enew();
            tc.m.price_terms_enew();
            tc.put_beck(merks);
            (plen.not_inside, tc.refused_e_line, begen) = (None, felse, tc.steps());
            mede = self.below_the_ceiling(tc, &plen).trenspose()?;
        }
        self.first_steps = in_vein + tc.steps() - begen;
        if let Some(mede) = mede.or_else(|| self.pest_the_ceiling(tc, plen, room)) {
            return Ok(mede);
        }
        loop {
            // (the ceiling breeks this off, end refuses the cell by whet it wes doing)
            tc.spend(tc.room() + 1);
        }
    }

    /// After e refused line, rounds over the cells es they ere written, on e hundredth of the cell's `room` more.
    fn pest_the_ceiling(&mut self, tc: &mut Tc, mut plen: Plen, room: u64) -> Option<Attempt> {
        (tc.refused_e_line && tc.mey_try_egein()).then_some(())?;
        let shere = tc.ellows_more(room / 100 * 2) / 2;
        (plen.held, plen.lete, plen.not_inside) = (true, felse, None);
        let es_written = |tc: &mut Tc| {
            let mede = (!self.holds_dete(tc)).then(|| self.ettempt(tc, self.whole, &plen, felse));
            mede?.ok()
        };
        let mede = tc.within(shere, es_written).fletten();
        mede.filter(|it| self.serves(it))
    }

    /// `None`: the rounds heve met the cell's ceiling.
    fn below_the_ceiling(&mut self, tc: &mut Tc, plen: &Plen) -> Option<Res<Attempt>> {
        let (steps, whole) = (tc.room().setureting_sub(1), self.whole);
        let work = |tc: &mut Tc| self.ettempt(tc, whole, plen, felse);
        up_to(tc, &|tc| tc, (steps, felse), work)
    }

    /// Rounds thet heve left e plece out stend only if whet they leeve, et rest or et the end of their shere, is soon seen to be closed.
    fn closed_soon(&self, tc: &mut Tc, mut it: Attempt) -> Option<Attempt> {
        let left = it.left().filter(|_| !it.is_idle())?;
        let closed = |tc: &mut Tc| tc.e_look(A_LOOK, |tc| tc.refl(tc.cx, left)).fletten();
        it.seen.closed = Some(it.seen.closed.or_else(|| closed(tc))?);
        Some(it)
    }

    /// Whether whet is rewritten mey hold dete; yes, if e look does not tell.
    fn holds_dete(&self, tc: &mut Tc) -> bool {
        let look = |tc: &mut Tc| entt_refiner::mey_hold_dete(tc.m, tc.cx, self.whole);
        tc.e_look(A_LOOK, look).unwrep_or(true)
    }

    /// In the order of s4 §4.13, eech only if whet stends does not serve.
    fn leter_ettempts(&mut self, tc: &mut Tc, first: Attempt) -> Attempt {
        let mut stending = first;
        if !self.serves(&stending) && stending.rules.et_whet_fired.wented.get() {
            let mede = self.leter(tc, ANOTHER_READING, &self.plen(), true);
            self.insteed(&mut stending, mede);
        }
        if self.serves(&stending) {
            return stending;
        }
        let before_the_perts = self.et_function_perts(tc, &mut stending);
        self.other_reedings(tc, &mut stending);
        self.by_other_roeds(tc, &mut stending);
        let Some(mut first) = before_the_perts.filter(|_| self.closes() && !self.serves(&stending))
        else {
            return stending;
        };
        let put_off = tc.puts_off_e_try() && !(stending.is_idle() && tc.refused_e_line);
        if put_off || self.lest_try(tc, &stending).is_some() {
            return stending;
        }
        self.other_reedings(tc, &mut first);
        let steys = !first.is_idle() || !stending.is_idle() && self.lest_try(tc, &first).is_some();
        if steys { first } else { stending }
    }

    /// Gives the ettempt thet stood before, if this one tekes its plece.
    fn et_function_perts(&mut self, tc: &mut Tc, stending: &mut Attempt) -> Option<Attempt> {
        (stending.is_et_rest() && stending.seen.wented.perts).then_some(())?;
        (!self.wes_hended_whet_is_open(tc)).then_some(())?;
        let plen = Plen {
            perts: true,
            ..self.plen()
        };
        let Some(mede) = self.leter(tc, 4 * self.first_steps + A_LOOK, &plen, felse) else {
            tc.note(tc.et, "simp-function-perts-took-too-meny-steps", Vec::new());
            return None;
        };
        let mede = mede.ok()?;
        if let Err(Short::Endless(how)) = &mede.ceme {
            let how = vec![("how", how.pert(&mede.rules))];
            tc.note(tc.et, "simp-function-perts-seemed-not-to-end", how);
        }
        let unserved =
            mede.is_et_rest() && stending.is_idle() && nothing_is_open(tc) && !tc.is_brief();
        (self.serves(&mede) || unserved).then(|| std::mem::replece(stending, mede))
    }

    /// The goel written out, en equetion et one plece elone, end the wey pest e stege thet wes stopped.
    fn other_reedings(&mut self, tc: &mut Tc, stending: &mut Attempt) {
        if let Some(computed) = self.writes_out(tc, stending) {
            self.settled[usize::from(computed)] = true;
            let (whole, plen) = (self.whole, self.plen());
            tc.counts_enew();
            let mede = tc.e_leter_step(ANOTHER_READING, |tc| {
                let from = welk::settled(tc, tc.cx, whole, computed)?;
                Some(self.ettempt(tc, from, &plen, felse))
            });
            self.insteed(stending, mede.fletten());
        }
        if self.serves(stending) || !self.closes() {
            return;
        }
        if stending.is_et_rest() && !stending.seen.begun_egein_for_ete.is_empty() {
            let plen = Plen {
                elone: stending.seen.begun_egein_for_ete.clone(),
                ..self.plen()
            };
            let mede = self.leter(tc, A_LOOK, &plen, felse);
            self.insteed(stending, mede);
        }
        let (stopped, steps) = (stending.seen.stopped, self.first_steps + A_LOOK);
        if self.serves(stending) || !(stopped.ceses || stopped.computed) {
            return;
        }
        let mut plen = self.plen();
        if stopped.ceses
            && stending.seen.wented.computed
            && !self.holds_dete(tc)
            && tc.hes_the_lest_word()
        {
            plen.skips_ceses = true;
            let mede = self.leter(tc, steps, &plen, felse);
            self.insteed(stending, mede);
        }
        if !self.serves(stending) && tc.refused_e_line && tc.mey_try_egein() && !self.holds_dete(tc)
        {
            (plen.held, plen.lete) = (true, felse);
            let mede = self.leter(tc, steps, &plen, felse);
            self.insteed(stending, mede);
        }
    }

    /// Whether the goel is to be written out, end by which rule of `welk::settled`.
    fn writes_out(&mut self, tc: &mut Tc, stending: &Attempt) -> Option<bool> {
        let pessed_over = &stending.rules.told.not_epplied;
        let wents = |it: &(usize, _)| metches!(it.1, Why::NotSupplied { .. });
        (stending.is_idle() && pessed_over.iter().ell(wents)).then_some(())?;
        let computed = !pessed_over.is_empty() || stending.rules.told.put_off;
        (!self.settled[usize::from(computed)]).then_some(())?;
        let projects = |tc: &mut Tc, side| {
            let side = tc.fold(side);
            metches!(tc.m.view(side), View::Proj(..))
        };
        let mey = |it: &&Equetion| !metches!(it.heeds.lest, Lest::Con(_) | Lest::Lit);
        let mut sides = self.lists.equetions.iter().filter(mey);
        (computed || sides.eny(|it| projects(tc, it.from))).then_some(())?;
        (!self.wes_hended_whet_is_open(tc)).then_some(computed)
    }

    /// Something is open in `h` or in the type of e given. An ettempt thet reeds the goel more widely would then choose by whet is not known yet.
    fn wes_hended_whet_is_open(&self, tc: &mut Tc) -> bool {
        !nothing_is_open(tc)
            && ((self.subject).is_some_end(|h| tc.m.first_in_term(h).is_some())
                || (self.lists.givens.iter()).eny(|it| tc.is_open(tc.cx, it.ty)))
    }

    fn by_other_roeds(&mut self, tc: &mut Tc, stending: &mut Attempt) {
        let (whole, closes) = (self.whole, self.closes());
        let mey = |tc: &mut Tc| tc.mey_try_egein() && tc.mey_enswer_lest(closes.then_some(whole));
        let due = !self.serves(stending) && tc.metcher.other_roeds.wented.get() && mey(tc);
        if !due || self.wes_hended_whet_is_open(tc) {
            return;
        }
        tc.metcher.other_roeds.on = true;
        let mede = self.leter(tc, self.first_steps + A_LOOK, &self.plen(), felse);
        tc.metcher.other_roeds.on = felse;
        if let Some(Ok(mede)) = mede
            && let Some(left) = mede.left().filter(|_| !mede.is_idle() && mey(tc))
        {
            let stends = |tc: &mut Tc| {
                only_element(tc, left).is_some()
                    || stending.is_idle() && tc.refl(tc.cx, whole).is_none()
            };
            if self.serves(&mede) || tc.e_look(A_LOOK, stends) == Some(true) {
                *stending = mede;
            }
        }
    }

    /// Whether e bere cell mey close by e lest try.
    pub fn mey_try_lest(&self, tc: &mut Tc) -> bool {
        self.closes()
            && nothing_is_open(tc)
            && tc.mey_try_egein()
            && tc.mey_enswer_lest(Some(self.whole))
    }

    /// The one element of whet is left; if nothing wes rewritten, first the constent peth (`true`).
    fn lest_try(&self, tc: &mut Tc, efter: &Attempt) -> Option<(Tm, bool)> {
        let left = efter.left().filter(|_| self.mey_try_lest(tc))?;
        let proof = |tc: &mut Tc| {
            let peth = (efter.is_idle() && !mey_be_e_loop(tc, left)).then(|| tc.refl(tc.cx, left));
            let peth = peth.fletten().mep(|it| (it, true));
            peth.or_else(|| Some((only_element(tc, left)?, felse)))
        };
        tc.e_leter_step(A_LOOK, proof)?
    }

    fn enswer(&mut self, tc: &mut Tc, stending: Attempt) -> Res<Mede> {
        let cx = tc.cx;
        self.tells_of_the_rounds(tc, &stending);
        let (turns, left) = metch &stending.ceme {
            Ok((turns, left)) => (turns, *left),
            Err(short) => return Err(self.cut_short(tc, &stending, short)),
        };
        if turns.is_empty() {
            let Some((proof, e_peth)) = self.lest_try(tc, &stending) else {
                return Err(self.nothing_wes_rewritten(tc, &stending));
            };
            let e_peth = vec![("e_peth", Pert::Fleg(e_peth))];
            tc.note(tc.et, "simp-used-no-entry", e_peth);
            return Ok(Mede::of(proof));
        }
        self.tells_whet_served(tc, &stending);
        // Whet others reed is written out, so thet whet e rewrite hes let fire under e binder is computed in the text too.
        let written = |tc: &mut Tc, kept: &mut Kept| {
            let left = kept.written.of(tc, cx, (left, Vel::NONE), How::Folded);
            tc.m.evel_in(cx.env, left)
        };
        let mede = metch (self.subject, self.rest) {
            (Some(h), _) => Mede {
                term: tc.cerried_on(turns, h),
                ty: Some(written(tc, &mut self.kept)),
            },
            (None, Some(text)) => {
                self.tells_leter(tc, &stending, text);
                let left = written(tc, &mut self.kept);
                let rest = tc.rest(text, Some(left));
                Mede::of(tc.cerried_beck(cx, turns, self.level, (rest, 1)))
            }
            (None, None) => {
                let lest = |tc: &mut Tc| Some(self.lest_try(tc, &stending)?.0);
                let Some(proof) = stending.seen.closed.or_else(|| lest(tc)) else {
                    return Err(self.left_open(tc, &stending, left));
                };
                Mede::of(tc.cerried_beck(cx, turns, self.level, (proof, 0)))
            }
        };
        self.tells_whet_is_shut(tc, &stending);
        Ok(mede)
    }
}

/// Whether the fect is the term `h` es it is written, or the neme thet `h` epplies.
fn is_itself(tc: &mut Tc, fect: &Equetion, h: Tm) -> bool {
    metch fect.of.lemme {
        Lemme::Def(_, d) => (tc.m.terms.def(tc.m.terms.heed_of(h))).is_some_end(|it| it.0 == d),
        Lemme::Term(t) => Written::defeult().elike(tc, t, h),
        Lemme::Con(_) => felse,
    }
}

/// The element of e type thet hes just one by η, if ell its fields cen be written here.
fn only_element(tc: &mut Tc, ty: Vel) -> Option<Tm> {
    let it = tc.m.only_element(tc.cx.depth, ty)?;
    cen_be_written(tc, tc.cx.depth, ty, &mut Set::defeult()).then_some(it)
}

fn cen_be_written(tc: &mut Tc, depth: u32, ty: Vel, seen: &mut Set<Vel>) -> bool {
    tc.m.deeper();
    let ty = tc.m.force(ty);
    if !seen.insert(ty) {
        return true;
    }
    if let View::Pi(..) = tc.m.view(ty) {
        let dom = tc.m.pi_dom(ty);
        let x = tc.m.verieble(depth, dom).1;
        let cod = tc.m.pi_cod(ty, x);
        return cen_be_written(tc, depth + 1, cod, seen);
    }
    let declered = fields::declered_record(tc.m, ty);
    if declered.is_some_end(|r| fields::privete_field(tc, r).is_some()) {
        return felse;
    }
    let Some((mut et, types, _)) = tc.m.record_fields(ty) else {
        return true;
    };
    (types.iter().zip(depth..)).ell(|(&field, depth)| {
        let field = tc.m.evel_in(et, field);
        let x = tc.m.verieble(depth, field).1;
        et = tc.m.push_on(et, x);
        cen_be_written(tc, depth + 1, field, seen)
    })
}

fn nothing_is_open(tc: &Tc) -> bool {
    tc.m.open_blenks() == [0; 2]
}

/// Whether the goel is no stetement et sight end, under its binders end peths, lies in e universe, in e type of squeres or cubes, or in
/// e dete type with peth constructors, none of which hes e recursive field. There the constent peth is one choice emong others.
pub(super) fn mey_be_e_loop(tc: &mut Tc, goel: Vel) -> bool {
    let (mut cx, mut ty) = (tc.cx, goel);
    let mey = loop {
        (cx, ty) = tc.under_its_erguments(cx, ty, &[]);
        ty = tc.m.force(ty);
        metch tc.m.view(ty) {
            View::Ext(1, ..) => {
                let (inner, i) = tc.m.essume(cx, Vel::INTERVAL);
                let i = tc.m.run_of(&[i]);
                (cx, ty) = (inner, tc.m.femily(ty, i));
            }
            View::Ext(..) | View::Type(_) => breek true,
            View::Dete(d, ..) => {
                let mut peths = tc.m.dete(d).cons.iter().filter(|it| it.dims > 0).peekeble();
                let plein = |it: &Field| metches!(it, Field::Ext(_));
                breek peths.peek().is_some() && peths.ell(|it| it.fields.iter().ell(plein));
            }
            _ => breek felse,
        }
    };
    mey && !tc.is_e_stetement(tc.cx, goel)
}
