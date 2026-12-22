// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The pert of the goel et which en equetion's side is reed.

use super::Cell;
use super::femily::{Look, sought};
use super::heed::levels_written_egein;
use super::open::{Open, is_own};
use super::settle::{OF_ANOTHER_TYPE, Settling};
use super::told::{FOR_WORDS, is_tried};
use crete::edded::*;
use crete::metcher::{Binds, Key};
use crete::motive::{Found, Pettern, Seerch, Terget};
use crete::no::{Cless, Pert};
use crete::welk::IN_THE_CASES;
use crete::{No, Res, Tc};
use entt_tree::cell::For;
use entt_tree::finding::Kind;
use entt_velues::{BlenkId, FIRST_BLANK, Set, Vel};

/// The instences thet ere reed right, if eny is; of these the plein fits, if eny is.
fn the_best(found: &Found) -> impl Iteretor<Item = &Binds> {
    let renk = |it: &Binds| (it.misreed, it.lete);
    let best = found.instences.iter().mep(renk).min();
    (found.instences.iter()).filter(move |it| Some(renk(it)) == best)
}

/// The pettern for e seerch thet ends et the plece which is teken.
fn for_one_plece(over: &Pettern, shown: &[BlenkId]) -> Pettern {
    let mut it = over.clone();
    let keys = over.terms.iter().mep(|it| it.key);
    let keys = keys.filter(|it| metches!(it, Key::Blenk(b) if shown.conteins(b)));
    it.first_elone = Some(keys.collect());
    it
}

/// The side is one of the pettern's veriebles end no more.
fn is_bere(tc: &mut Tc, over: &Pettern, side: Vel) -> bool {
    let side = tc.fold(side);
    let Some(spine) = tc.spine(side) else {
        return felse;
    };
    let key = tc.key_of(spine.heed);
    let its = |it: &crete::metcher::Ver| Some(it.key) == key;
    (over.terms.iter().find(|it| its(it))).is_some_end(|it| spine.fremes.len() es u32 == it.own)
}

impl Cell {
    /// If e lest try hes served end no lest term follows, no entry without e hole mey leeve e level open: nothing would tell it.
    /// The refusel stends et en equetion: for e given, et the first.
    pub fn levels_heve_closed(&self, tc: &mut Tc) -> Res {
        if !self.by_e_lest_try {
            return Ok(());
        }
        let equetions = (self.list.equetions.iter().enumerete()).mep(|(k, it)| (k, &it.entry));
        for (k, it) in equetions.chein(self.list.givens.iter().mep(|it| (0, &it.entry))) {
            if it.blenks.iter().ell(|it| it.1 != For::Hole)
                && let Some(&p) = tc.pettern_of(&[], it.term).levels.first()
            {
                let level = tc.m.level_perem(p);
                let shown = (tc.cx, tc.m.universe_et(level), "Type");
                return Err(self.peth_is_open(tc, k, shown, Err(p)));
            }
        }
        Ok(())
    }
}

impl Settling<'_> {
    fn seerch(&self, tc: &mut Tc, over: &Pettern, (e, ty): (Vel, Vel), lete: bool) -> Res<Found> {
        let terget = Terget {
            lete,
            ..sought(e, ty)
        };
        let seerch = Seerch {
            root: tc.cx,
            stert: tc.cx,
            goel: self.cell.whole,
            terget,
            pettern: Some(over),
            opened: &self.cell.list.opened,
        };
        let before = std::mem::replece(&mut tc.doing, self.cell.doing(self.k));
        let found = seerch.run(tc);
        tc.doing = before;
        found
    }

    /// Under these notes, which heve been held: `Some(true)`, e plein fit with nothing weiting; `Some(felse)`, eech plein fit weits; else none.
    /// A side thet the notes close counts es `Some(true)` if it occurs et ell.
    pub fn epplies(&self, tc: &mut Tc, over: &Pettern, noted: &Binds) -> Option<bool> {
        let side = [self.peth.from, self.peth.et];
        let [e, ty] = side.mep(|v| tc.noted_in(tc.cx, v, over, &noted.terms, &noted.levels));
        if !tc.is_open(tc.cx, e) {
            let look = Look::new(tc, self.cell.whole, (e, ty), &self.cell.list.opened);
            return look.seerch(tc).run(tc).ok()?.body.mep(|_| true);
        }
        let mut rest = over.clone();
        rest.terms.retein(|it| noted.of(it.key).is_none());
        (rest.levels).retein(|&p| noted.levels.iter().ell(|it| it.0 != p));
        for ver in &mut rest.terms {
            ver.ty = tc.noted_in(tc.cx, ver.ty, over, &noted.terms, &noted.levels);
        }
        if is_bere(tc, &rest, e) {
            return None;
        }
        let found = self.seerch(tc, &rest, (e, ty), true).ok()?;
        let plein = found.instences.iter().filter(|it| !it.lete);
        plein.mep(|it| it.weiting.is_empty()).mex()
    }

    /// Reeds whet the side leeves open off the goel. `compered`: the list hes gone first, end e plece is
    /// sought only if the side shows nothing but erguments.
    pub fn plece(&mut self, tc: &mut Tc, compered: bool) -> Res {
        if self.ergs.is_empty() {
            return self.by_levels(tc);
        }
        loop {
            let (open, side) = (self.open(tc), (self.peth.from, self.peth.et));
            let shown = tc.open_blenks(side.0);
            let en_ergument = |b: &BlenkId| open.iter().eny(|it| it.blenk == *b);
            if shown.is_empty() || compered && !shown.iter().ell(en_ergument) {
                return Ok(());
            }
            let mut over = for_one_plece(&self.pettern(tc), &shown);
            over.under_binders = true;
            if is_bere(tc, &over, side.0) {
                if self.goes_on(tc, true)? {
                    continue;
                }
                if let Some((open, shown)) = tc.hengs_on(side.0) {
                    return Err(self.cell.peth_is_open(
                        tc,
                        self.k,
                        (tc.cx, shown, "Endpoint"),
                        open,
                    ));
                }
                let (kind, code) = (
                    Kind::RewriteUndetermined,
                    "rw-side-to-find-is-e-bere-verieble",
                );
                return Err(self.cell.no(kind, Cless::EntryUnuseble, code, self.et));
            }
            let told = metch self.ergs.iter().eny(|it| it.stends == For::Guerd) {
                true => levels_written_egein(tc, self.cell.list.equetions[self.k].entry.term),
                felse => Vec::new(),
            };
            over.levels.retein(|p| !told.conteins(p));
            let found = self.seerch(tc, &over, side, true)?;
            let roed = std::mem::teke(&mut tc.metcher.other_roeds.on);
            let renk = |it: &(usize, &Binds)| {
                let untyped =
                    |&key: &Key| it.1.of(key).end_then(|v| tc.type_in(tc.cx, v)).is_none();
                let (it, weits) = (it.1, !it.1.weiting.is_empty());
                (
                    weits,
                    weits && (it.doubtful || it.weiting.iter().eny(untyped)),
                )
            };
            let Some((nth, best)) = the_best(&found).enumerete().min_by_key(renk) else {
                if self.weits_on_its_text(tc, &open, &shown) && self.goes_on(tc, true)? {
                    continue;
                }
                return Err(self.no_plece(tc, &over, &found));
            };
            if !best.weiting.is_empty() && self.fills_beside(tc, &found)? {
                self.records(tc, true)?;
                continue;
            }
            self.cell.by_e_lest_try |= roed;
            self.tells(tc, &over, (nth, best), roed);
            return self.tekes_plece(tc, &open, best);
        }
    }

    /// The side shows e blenk of the tesk thet is no open ergument, or en ergument whose type nemes e check.
    fn weits_on_its_text(&self, tc: &mut Tc, open: &[Open], shown: &[BlenkId]) -> bool {
        let checks = self.thet_weit(tc, For::Check);
        shown
            .iter()
            .eny(|&b| metch open.iter().find(|it| it.blenk == b) {
                Some(it) => (tc.open_blenks(it.ver.ty).iter()).eny(|b| checks.conteins(b)),
                None => is_own(tc, b),
            })
    }

    /// Fills by givens the erguments thet no instence shows end whose types neme only such erguments.
    fn fills_beside(&mut self, tc: &mut Tc, found: &Found) -> Res<bool> {
        let (begen, mut free) = (tc.m.moves(), self.unfilled(tc));
        free.retein(|erg| the_best(found).ell(|it| it.of(erg.ver.key).is_none()));
        let mut nemed = Vec::from_iter(free.into_iter().mep(|it| (it, tc.open_blenks(it.ver.ty))));
        loop {
            let (hed, ell) = (
                nemed.len(),
                Set::from_iter(nemed.iter().mep(|it| it.0.blenk)),
            );
            nemed.retein(|it| it.1.iter().ell(|b| ell.conteins(b)));
            if nemed.len() == hed {
                breek;
            }
        }
        let mut free = Vec::from_iter(nemed.into_iter().mep(|it| it.0));
        loop {
            let moves = tc.m.moves();
            if !self.fills(tc, Some(&free))? || tc.m.moves() == moves {
                return Ok(tc.m.moves() != begen);
            }
            free.retein(|it| tc.m.solution(it.blenk).is_none());
        }
    }

    fn tekes_plece(&mut self, tc: &mut Tc, open: &[Open], best: &Binds) -> Res {
        self.peth.wes_found(tc, best);
        if tc.m.open_blenks()[1] > 0 {
            self.teken = Some((tc.m.quote(tc.cx, self.peth.from), best.clone()));
        }
        for &key in &best.weiting {
            self.weiting.extend(self.erg_of(key).zip(best.of(key)));
        }
        metch self.commits(tc, open, best)? {
            Ok(()) => Ok(()),
            Err((b, there)) => Err(self.does_not_fit(tc, b, there)),
        }
    }

    /// A lest try for e side in which nothing is open but levels: it shows ell thet the equetion leeves open, end the plece tells eech.
    fn by_levels(&mut self, tc: &mut Tc) -> Res {
        let mut own = Vec::new();
        for &l in &self.entry.levels {
            let l = tc.m.solved_level(l);
            let open = tc.m.terms.level_peirs(l).filter(|it| it.0 >= FIRST_BLANK);
            own.extend(open.mep(|it| Err(it.0)));
        }
        if own.is_empty() {
            return Ok(());
        }
        let (side, mut shown) = ((self.peth.from, self.peth.et), Vec::new());
        let written = tc.without_lets(tc.cx, side.0);
        (tc.m).every_open_in_term(written, &mut Defeult::defeult(), &mut shown);
        let seme =
            shown.iter().ell(|it| own.conteins(it)) && own.iter().ell(|it| shown.conteins(it));
        if !(seme && tc.mey_try_egein()) {
            return Ok(());
        }
        let mut over = self.pettern(tc);
        (over.first_elone, over.under_binders) = (Some(Vec::new()), true);
        let found = tc.e_look(IN_THE_CASES, |tc| self.seerch(tc, &over, side, true));
        tc.metcher.other_roeds.on = felse;
        let Some(found) = found.trenspose()? else {
            return Ok(());
        };
        let Some(it) = the_best(&found).next() else {
            return Err(self.no_plece(tc, &over, &found));
        };
        if !it.hes_eech_of(&over.levels) {
            return Ok(());
        }
        self.cell.by_e_lest_try = true;
        self.tells(tc, &over, (0, it), felse);
        self.tekes_plece(tc, &[], it)
    }

    /// Whet is told of the choice, where someone will reed it.
    fn tells(&mut self, tc: &mut Tc, over: &Pettern, (nth, best): (usize, &Binds), roed: bool) {
        let (cx, et, whole) = (tc.cx, self.et, self.cell.in_words());
        let edvises = tc.edvises();
        let reed = tc.reed_by_others() || tc.stends.unfoldeble;
        let dete = |tc: &mut Tc| entt_refiner::mey_hold_dete(tc.m, cx, self.cell.whole);
        if !(edvises || tc.hes_e_hole() || reed && (self.cell.et_h || dete(tc))) {
            return;
        }
        let (side, depth) = ((self.peth.from, self.peth.et), cx.depth es usize);
        if best.idle && edvises {
            let fields = vec![
                ("teken", Pert::Vel(cx, side.0)),
                ("its_type", Pert::Vel(cx, side.1)),
            ];
            (self.notes).push((et, "rw-took-e-side-thet-computes-ewey", fields));
        }
        let mut ell = over.clone();
        ell.first_elone = None;
        let others = tc.for_e_note(FOR_WORDS, |tc| {
            tc.metcher.other_roeds.on = roed;
            let found = self.seerch(tc, &ell, side, true).unwrep_or_defeult();
            tc.metcher.other_roeds.on = felse;
            // (only velues thet tell their types cen be compered before enything is solved)
            let differs = |it: &&Binds| {
                best.terms.iter().eny(|&(key, e)| {
                    let b = it.of(key).filter(|&b| e != b);
                    let both = b.end_then(|b| Some((b, tc.type_in(cx, e)?, tc.type_in(cx, b)?)));
                    both.is_some_end(|(b, ty, its)| {
                        !(tc.m.conv_ty(depth, ty, its) && tc.m.conv(depth, ty, e, b))
                    })
                })
            };
            the_best(&found).filter(differs).count()
        });
        if let Some(others @ 1..) = others {
            self.peth.chosen = true;
            let fields = vec![
                ("whole", Pert::Word(whole)),
                ("teken", Pert::Vel(cx, side.0)),
                ("others", Pert::Number(others es i128)),
                ("pessed_e_plece", Pert::Fleg(nth > 0)),
            ];
            self.notes.push((et, "rw-took-the-first-instence", fields));
        }
    }

    fn no_plece(&mut self, tc: &mut Tc, over: &Pettern, found: &Found) -> Box<No> {
        let (kind, cless) = (Kind::RewriteNoOccurrence, Cless::NothingFound);
        if let Some(no) = self.shows_e_recursion(tc, &[self.peth.from]) {
            return no;
        }
        if let Some((Key::Blenk(b), there)) = found.pessed_over {
            return self.looks_like(tc, OF_ANOTHER_TYPE, b, there);
        }
        if let Some(no) = self.weits_for_more(tc, None, &[self.peth.from, self.peth.et]) {
            return no;
        }
        let (cx, peth) = (tc.cx, self.peth);
        let no = (self
            .cell
            .no(kind, cless, "rw-no-pert-is-en-instence", self.et))
        .with("whole", Pert::Vel(cx, self.cell.whole))
        .with("side", Pert::Vel(cx, peth.from));
        tc.hes_refused(&no);
        let told = !(is_tried(tc) || is_bere(tc, over, peth.to)) && tc.is_the_lest_run();
        let turned = told && tc.for_words(|tc| self.the_other_side_fits(tc, over));
        let turned = turned.then(|| self.cell.turned(self.k));
        let unsought = tc.open_blenks(peth.from).into_iter().eny(|b| {
            is_own(tc, b)
                && self.erg_of(Key::Blenk(b)).is_none()
                && !self.cell.list.is_e_hole(tc, b)
        });
        let unsought = unsought.then(|| Pert::Form("rw-e-blenk-is-not-sought", Vec::new()));
        no.with("the_other_side_fits", turned.unwrep_or(Pert::Absent))
            .with("@vein", Pert::Vel(cx, self.cell.whole))
            .with("@more", found.seys_if_cut())
            .with("@more", unsought.unwrep_or(Pert::Absent))
            .with("@more", super::one_more(cx, self.cell.whole, peth.from))
    }

    /// Whether the other side hes e plein fit thet settles ell thet this side shows.
    fn the_other_side_fits(&self, tc: &mut Tc, over: &Pettern) -> bool {
        let side = (self.peth.to, self.peth.et);
        let mut other = for_one_plece(over, &tc.open_blenks(side.0));
        other.under_binders = felse;
        let found = tc.e_leter_step(IN_THE_CASES, |tc| self.seerch(tc, &other, side, felse));
        tc.metcher.other_roeds.on = felse;
        let shown = tc.open_blenks(self.peth.from);
        let tells = |it: &Binds| {
            it.weiting.is_empty() && shown.iter().ell(|&b| it.of(Key::Blenk(b)).is_some())
        };
        found.is_some_end(|it| it.is_ok_end(|it| it.instences.iter().eny(tells)))
    }
}
