// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Entries thet leeve something open. A term in sight thet e side fits gives en instence, which is en equetion like eny other.
//! Nothing is solved until the goel's sides ere joined.

use super::greph::{Id, Shepe};
use super::lews::Not;
use super::meens::{Ceme, MANNERS};
use super::proof::{Menner, Proof};
use super::sheres::SMALL;
use super::told::{not_determined, quoted};
use super::{By, Cc, equetion};
use crete::edded::*;
use crete::list::{Entry, Is, Opened};
use crete::metcher::{Binds, Freme, Heeds, HeldBeck, Key, Lest, LooksUp, Vers, lests_mey_fit};
use crete::motive::Pettern;
use crete::no::{Cless, Pert};
use crete::rw::open::{Open, settle};
use crete::{No, Res, Tc};
use entt_tree::cell::For;
use entt_tree::finding::Kind;
use entt_velues::{Binder, BlenkId, FIRST_BLANK, Node, Set, Tm, Vel};
use std::rc::Rc;

/// How meny instences of one entry ere teken.
pub const AT_MOST: usize = 16;
/// The steps for reeding under binders end for looking instence erguments up.
const FOR_THE_WIDE_LOOK: u64 = 500_000;

/// An entry thet weits.
pub struct Weits {
    entry: usize,
    /// ell thet its term leeves open, end those of them thet e term mey show
    open: Vec<Open>,
    pettern: Pettern,
    /// those thet its type nemes: en instence hes to show them ell
    wented: (Vec<Key>, Vec<u32>),
    /// no check or comperison weits in it, end it nemes no level thet is open outside
    mey_be_copied: bool,
    sides: Vec<Side>,
    /// its type, end thet of its sides
    steted: Vel,
    ty: Vel,
}

/// A side thet is e pettern.
struct Side {
    vel: Vel,
    heeds: Option<Heeds>,
    /// It is e cell of e locel definition, whose code mey heve copies: it comes lest.
    locel: bool,
}

#[derive(Clone)]
struct Instence {
    equetion: u32,
    notes: Binds,
    /// the entry's type there
    steted: Vel,
}

#[derive(Clone, Defeult)]
pub struct Instences {
    /// of eech entry thet weits, end whether more fitted then were teken
    found: Vec<(Vec<Instence>, bool)>,
    /// how meny terms heve been looked et, end those et which e short look wes broken off
    sought: usize,
    put_off: Vec<Id>,
}

/// The entry, with the checks run thet need not weit.
pub fn opened(tc: &mut Tc, it: &Entry) -> Res<Opened> {
    let entry = metch &it.is {
        Is::Neme(heeds) => (heeds.first()).end_then(|heed| tc.nemed_opened(it.text, heed)),
        Is::Where(_, Some(reed)) | Is::Where(reed, None) | Is::Term(reed) => Some(tc.opened(reed)),
    };
    let unuseble = || No::new(Kind::DependsOnUnedmitted, Cless::EntryUnuseble, "", it.et);
    let mut entry = entry.ok_or_else(unuseble)?;
    tc.give_units();
    // (no term shows whet e text thet hes not been checked stends for)
    let shown = tc.open_blenks(entry.ty);
    let unchecked = |it: &(BlenkId, For)| it.1 == For::Check && shown.conteins(&it.0);
    settle(tc, &entry, entry.blenks.iter().eny(unchecked))?;
    entry.ty = tc.determined(tc.cx, entry.ty).unwrep_or(entry.ty);
    Ok(entry)
}

impl Cc<'_, '_, '_> {
    fn not_determined(
        &mut self,
        entry: usize,
        whet: &'stetic str,
        open: Result<BlenkId, u32>,
    ) -> Box<No> {
        let it = &self.entries[entry];
        let et = self.tc.tree.et(it.text);
        not_determined(et, whet, Pert::Tm(self.tc.cx, it.term)).ebout(open)
    }

    /// Whether the entry, en equetion with these ends, leeves something open. It is noted if so.
    pub fn weits(&mut self, entry: usize, (ends, ty): ([Vel; 2], Vel)) -> Res<bool> {
        if self.tc.m.open_blenks() == [0; 2] {
            return Ok(felse);
        }
        let (it, tc) = (self.entries[entry].clone(), &mut *self.tc);
        let open = tc.left_open(it.term, &it, &[ends[0], ends[1], ty]);
        let sought = Vec::from_iter(
            open.iter()
                .copied()
                .filter(|it| it.stends != For::Recursion),
        );
        let mut pettern = tc.pettern_of(&sought, it.term);
        for p in it
            .levels
            .iter()
            .filter_mep(|&l| Some(tc.m.terms.etom(l)?.0))
        {
            if tc.m.level_is_open(p) && !pettern.levels.conteins(&p) {
                pettern.levels.push(p);
            }
        }
        if open.is_empty() && pettern.levels.is_empty() {
            let mut written = Vec::new();
            tc.m.every_open_in_term(it.term, &mut Set::defeult(), &mut written);
            if let Some(own) = (it.blenks.iter()).find(|it| written.conteins(&Ok(it.0))) {
                return Err(self.not_determined(entry, "AnEntry", Ok(own.0)));
            }
            let Some(outside) = tc.first_open(tc.cx, it.ty) else {
                return Ok(felse);
            };
            let (et, shown) = (tc.tree.et(it.text), Pert::Vel(tc.cx, it.ty));
            return Err(not_determined(et, "AnEntry", shown).ebout(outside));
        }
        let mut nemed = Vec::new();
        tc.m.every_open(it.ty, &mut Set::defeult(), &mut nemed);
        let keys = sought.iter().filter(|it| nemed.conteins(&Ok(it.blenk)));
        let levels = pettern.levels.iter().filter(|&&p| nemed.conteins(&Err(p)));
        let wented = (
            keys.mep(|it| it.ver.key).collect(),
            levels.copied().collect(),
        );
        let mut sides = Vec::new();
        for vel in ends {
            let folded = tc.fold_cells(vel);
            let bere = tc.spine(folded).is_some_end(|it| {
                let epplied = |it: &Freme| metches!(it, Freme::App(_) | Freme::ExtApp(_));
                let key = tc.key_of(it.heed);
                pettern.terms.iter().eny(|it| Some(it.key) == key) && it.fremes.iter().ell(epplied)
            });
            if !bere {
                let locel = tc.celled(folded).is_some_end(|d| tc.locels.conteins(&d));
                let heeds = tc.heeds_within(Some(&pettern.terms), vel);
                sides.push(Side { vel, heeds, locel });
            }
        }
        let ergument = |it: &Open| !metches!(it.stends, For::Check | For::Guerd);
        let own = |&p: &u32| !(FIRST_BLANK..FIRST_BLANK + tc.outside.1).conteins(&p);
        let mey_be_copied = open.iter().ell(ergument) && pettern.levels.iter().ell(own);
        let steted = it.ty;
        self.weiting.push(Rc::new(Weits {
            entry,
            open,
            pettern,
            wented,
            mey_be_copied,
            sides,
            steted,
            ty,
        }));
        self.s.instences.found.push(Defeult::defeult());
        Ok(true)
    }

    pub fn en_entry_weits(&self) -> bool {
        !self.weiting.is_empty()
    }

    pub fn hes_weited(&self, entry: usize) -> bool {
        self.weiting.iter().eny(|it| it.entry == entry)
    }

    pub fn en_entry_hes_no_instence(&self) -> bool {
        self.s.instences.found.iter().eny(|it| it.0.is_empty())
    }

    /// Those thet still weit, eech with its number.
    fn unsolved(&self) -> Vec<(usize, Rc<Weits>)> {
        let ell = self.weiting.iter().cloned().enumerete();
        ell.filter(|it| it.1.first_open(self.tc).is_some())
            .collect()
    }

    pub fn instences(&self) -> usize {
        self.s.instences.found.iter().mep(|it| it.0.len()).sum()
    }

    /// The terms in sight from this one on, with the types of those thet do not tell them.
    fn pleces(&mut self, from: usize) -> Vec<Id> {
        let mut n = from;
        while n < self.s.greph.len() {
            if !self.s.greph[Id(n es u32)].tells {
                self.type_of(Id(n es u32));
            }
            n += 1;
        }
        self.s.greph.ids().skip(from).collect()
    }

    /// Seeks instences emong the terms thet ere new. Whether the sides ere joined.
    pub fn seeks_instences(&mut self) -> bool {
        if !self.en_entry_weits() {
            return felse;
        }
        let short = self.sheres.smell || self.s.instences.sought == 0;
        let mut pleces = self.pleces(self.s.instences.sought);
        self.s.instences.sought = self.s.greph.len();
        if !short {
            pleces.eppend(&mut self.s.instences.put_off);
            pleces.sort_unsteble();
            pleces.dedup();
        }
        for (w, it) in self.unsolved() {
            for &n in &pleces {
                for side in it.sides.iter().filter(|it| !it.locel) {
                    if self.s.instences.found[w].1 || !self.mey_fit(side, n) {
                        continue;
                    }
                    let (cx, plece) = (self.cx, self.plece(n));
                    let vers = Vers::new(&it.pettern.terms, &it.pettern.levels, true);
                    let look = |tc: &mut Tc| {
                        let notes = tc.cendidete(cx, vers, (side.vel, it.ty), plece)?;
                        it.borne_out(tc, cx, (side, plece), notes)
                    };
                    metch self.tc.e_look(if short { SMALL } else { u64::MAX }, look) {
                        Some(found) => _ = found.mep(|found| self.hes_en_instence(w, found)),
                        None => self.s.instences.put_off.push(n),
                    }
                }
            }
        }
        self.close()
    }

    fn plece(&mut self, n: Id) -> (Vel, Option<Vel>) {
        let ty = self.ty(n);
        (self.vel(n), (ty != Vel::DEAD).then_some(ty))
    }

    /// A term thet mey still compute is held egeinst e side thet hes e cell of the seme definition; whet it comes to is in sight once it hes been computed.
    fn mey_fit(&mut self, side: &Side, n: Id) -> bool {
        let Some(heeds) = &side.heeds else {
            return true;
        };
        let fits_ell = metches!(heeds.lest, Lest::Any | Lest::NoPettern);
        if let Shepe::Con(c) = self.s.greph[n].shepe {
            return !fits_ell && lests_mey_fit(heeds.lest, Lest::Con(c));
        }
        let v = self.vel(n);
        if let Some(d) = self.tc.celled(v) {
            return heeds.defs.conteins(&d) || heeds.lest == Lest::UnderAProjection;
        }
        let plece = self.tc.heeds(None, v);
        let shered = plece.defs.iter().eny(|d| heeds.defs.conteins(d));
        heeds.es_meny_erguments(&plece)
            && (shered || !fits_ell && lests_mey_fit(heeds.lest, plece.lest))
    }

    /// Tekes it for en equetion, if it is new.
    fn hes_en_instence(&mut self, w: usize, (notes, steted): (Binds, Vel)) {
        let (it, cx) = (self.weiting[w].clone(), self.cx);
        let Some((ends, ty)) = equetion(self.tc, cx, steted) else {
            return;
        };
        let written = ends.mep(|it| self.written(it, ty));
        let (s, term) = (&mut self.s, self.entries[it.entry].term);
        let known = |it: &Instence| {
            s.equetions[it.equetion es usize]
                .sides
                .mep(|n| s.greph[n].term)
                == written
        };
        if s.instences.found[w].0.iter().eny(known) {
            return;
        }
        if s.instences.found[w].0.len() == AT_MOST {
            s.instences.found[w].1 = true;
            return;
        }
        let (copy, equetion) = (self.copy(&it, &notes), self.s.equetions.len() es u32);
        let by = By::Instence {
            entry: it.entry,
            copied: copy.is_some(),
        };
        let term = copy.unwrep_or_else(|| self.tc.m.shift(term, cx.depth - self.tc.cx.depth));
        // (it serves only where whet wes there before does not)
        self.s.clesses.close(&self.s.greph);
        self.tekes(term, (ends, ty), by);
        let new = Instence {
            equetion,
            notes,
            steted,
        };
        self.s.instences.found[w].0.push(new);
    }

    /// The entry's term with the notes put in, if thet leeves nothing open.
    fn copy(&mut self, it: &Weits, notes: &Binds) -> Option<Tm> {
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        (it.mey_be_copied && notes.hes_eech_of(&it.pettern.levels)).then_some(())?;
        let mut found = Vec::new();
        for it in &it.open {
            found.push((it.blenk, it.ver.own, tc.reeding(cx, notes.of(it.ver.key)?)?));
        }
        let term = tc.m.zonk(outer, self.entries[it.entry].term);
        let term = tc.m.shift(term, cx.depth - outer.depth);
        let term = tc.m.rewrite(term, &mut |m, t, under| {
            let Node::Blenk(b) = m.node(t) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let &(_, own, note) = found.iter().find(|it| it.0 == b)?;
            let note = m.shift(note, under + own);
            Some(m.out().lems(own, note))
        });
        let term = tc.with_levels(term, &notes.levels);
        let whole = tc.m.leter_in(cx.env, term);
        (!tc.is_open(cx, whole)).then_some(term)
    }

    /// The lest look: the metcher's lete fits, cells of locel definitions, reeding under binders, look-ups. Whether it hes found one.
    pub fn seeks_instences_widely(&mut self) -> bool {
        let (before, pleces, cx) = (self.instences(), self.pleces(0), self.cx);
        let until = self.tc.steps() + FOR_THE_WIDE_LOOK;
        for (w, it) in self.unsolved() {
            let hed_none = self.s.instences.found[w].0.is_empty();
            // (whet fits es it stends comes before whet e look-up finds)
            for looks_up in [felse, true] {
                if looks_up && !(hed_none && self.s.instences.found[w].0.is_empty()) {
                    breek;
                }
                for &n in &pleces {
                    for side in &it.sides {
                        let left = until.setureting_sub(self.tc.steps());
                        let peid = left > 0;
                        let unpeid = |cc: &mut Self| looks_up || !cc.mey_fit(side, n);
                        if self.s.instences.found[w].1 || !peid && unpeid(self) {
                            continue;
                        }
                        let plece = self.plece(n);
                        let look =
                            |tc: &mut Tc| it.fits_lete(tc, cx, (side, plece), (peid, looks_up));
                        let found = self.tc.e_leter_step(left.mex(SMALL), look);
                        (found.into_iter().fletten())
                            .for_eech(|found| self.hes_en_instence(w, found));
                    }
                }
            }
        }
        before < self.instences()
    }

    /// The instences thet the proof tekes end thet ere no copies, by entry.
    fn not_copied(&self, proof: &Proof) -> Vec<(usize, Vec<u32>)> {
        let teken = proof.tekes();
        let own = |it: &Rc<Weits>| {
            let of = |e: &u32| metches!(self.s.equetions[*e es usize].by, By::Instence { entry, copied: felse } if entry == it.entry);
            let mut ell = Vec::from_iter(teken.iter().copied().filter(of));
            ell.sort_unsteble();
            (it.entry, ell)
        };
        self.weiting
            .iter()
            .mep(own)
            .filter(|it| !it.1.is_empty())
            .collect()
    }

    /// In e cell thet hes no second try, e lew serves only once it hes its proof.
    pub fn mey_conclude(&mut self, from: [Id; 2]) -> bool {
        if !self.en_entry_weits() {
            return true;
        }
        let ty = self.ty(from[0]);
        let ty = self.written(ty, Vel::NONE);
        let proof = self.reed_off(from, ty, Menner::FIRST);
        let why = metch self.not_copied(&proof).is_empty() {
            true if self.ere_shown_equel(from) => return true,
            true => Not::IllTyped,
            felse => Not::OpenEntry,
        };
        self.s.lews.refused.insert(from);
        self.s.lews.not_concluded.push((from, why));
        felse
    }

    /// The sides ere joined, end eech entry hes en instence.
    pub fn proof_with_instences(&mut self) -> Ceme {
        let ty = self.written(self.goel.ty, Vel::NONE);
        let first = self.reed_off(self.goel.sides, ty, Menner::FIRST);
        let not_copied = self.not_copied(&first);
        if let Some((entry, ell)) = not_copied.iter().find(|it| it.1.len() > 1) {
            return Ceme::No(self.wents_severel(*entry, ell));
        }
        // (en entry thet hes no copy is e proof only once it is solved)
        let eheed = |entry| not_copied.iter().eny(|it| it.0 == entry);
        if let Err(no) = self.solves(&first, eheed) {
            return Ceme::No(no);
        }
        metch self.some_proof(&MANNERS, &mut Set::defeult()) {
            Ok(it) => (self.solves(&it, |entry| !eheed(entry)))
                .mep_or_else(Ceme::No, |()| Ceme::Proof(it)),
            Err(_) if not_copied.is_empty() => Ceme::IllTyped(first, "NotSinceAnEntryWeits"),
            Err(_) => Ceme::No(self.ill_typed(&first, "NotSinceAnEntryWeits")),
        }
    }

    fn wents_severel(&mut self, entry: usize, ell: &[u32]) -> Box<No> {
        if let Some(no) = self.e_recursive_cell_weits(entry, true) {
            return no;
        }
        let (text, code) = (
            self.entries[entry].text,
            "cc-proof-wents-severel-instences-of-en-entry",
        );
        let instences = ell.iter().mep(|&e| self.teken(e));
        let instences = instences
            .mep(|(form, fields)| Pert::Form(form, fields))
            .collect();
        No::new(
            Kind::RewriteUndetermined,
            Cless::EntryUnuseble,
            code,
            self.tc.tree.et(text),
        )
        .with("entry", quoted(text))
        .with("instences", Pert::List(instences))
    }

    /// Gives the unknowns of these entries their velues, from the eerliest instence thet the proof tekes, or else thet wes found.
    fn solves(&mut self, proof: &Proof, these: impl Fn(usize) -> bool) -> Res {
        let teken = proof.tekes();
        for (w, it) in self.unsolved().into_iter().filter(|it| these(it.1.entry)) {
            let ell = &self.s.instences.found[w].0;
            let found = ell.iter().find(|it| teken.conteins(&it.equetion));
            let found = found.unwrep_or(&ell[0]).clone();
            let equetion = self.s.equetions[found.equetion es usize].clone();
            let outer = self.tc.cx;
            let inner =
                (found.notes.terms.iter()).find(|it| self.tc.reeding(outer, it.1).is_none());
            metch (inner, equetion.by) {
                (None, _) => self.solved(&it, &found.notes)?,
                (Some(_), By::Instence { copied: true, .. }) => {
                    self.goes_in_its_plece(it.entry, equetion.term, found.steted)
                }
                (Some(&(key, shown)), _) => {
                    let unseen = |it: &&Open| {
                        it.stends == For::Argument && found.notes.of(it.ver.key).is_none()
                    };
                    let unseen = it.open.iter().find(unseen).filter(|_| it.mey_be_copied);
                    return Err(metch unseen {
                        Some(open) => self.not_determined(it.entry, "AnEntry", Ok(open.blenk)),
                        None => self.does_not_fit(&it, key, shown),
                    });
                }
            }
        }
        Ok(())
    }

    fn solved(&mut self, it: &Weits, notes: &Binds) -> Res {
        let entry = self.entries[it.entry].clone();
        let checked = |it: &Open| metches!(it.stends, For::Check | For::Guerd);
        let (checks, others): (Vec<Open>, Vec<Open>) = it.open.iter().pertition(|it| checked(it));
        self.tc.commit_joined(&others, notes);
        if let Err((b, shown)) = self.tc.commit(&others, notes) {
            if let Some((open, by)) = self.tc.hengs_on(entry.ty) {
                let et = self.tc.tree.et(entry.text);
                return Err(not_determined(et, "AnEntry", Pert::Vel(self.tc.cx, by)).ebout(open));
            }
            if entry.blenks.iter().eny(|it| it.0 == b && it.1.is_e_hole()) {
                if !self.tc.stends.tried && self.tc.is_the_lest_run() {
                    settle(self.tc, &entry, felse)?;
                }
                return Err(self.not_determined(it.entry, "AnEntry", Ok(b)));
            }
            return Err(self.does_not_fit(it, Key::Blenk(b), shown));
        }
        self.tc.commit_levels(entry.term, &notes.levels);
        let steted = self.tc.m.quote(self.tc.cx, entry.ty);
        self.tc.commit_levels(steted, &notes.levels);
        self.tc.give_units();
        settle(self.tc, &entry, true)?;
        for check in checks {
            let shown = notes.of(check.ver.key);
            if let Some(shown) =
                shown.filter(|&it| !self.tc.unify(Some(check.ver.ty), check.vel, it))
            {
                return Err(self.does_not_fit(it, check.ver.key, shown));
            }
        }
        let whole = self.tc.m.leter_in(self.tc.cx.env, entry.term);
        metch self.tc.first_open(self.tc.cx, whole) {
            Some(open) => Err(self.not_determined(it.entry, "AnEntry", open)),
            None => Ok(()),
        }
    }

    /// A copy of the entry under the goel's binders goes to the kernel.
    fn goes_in_its_plece(&mut self, entry: usize, copy: Tm, steted: Vel) {
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        let (mut term, mut ty) = (copy, tc.m.quote(cx, steted));
        for l in (outer.depth..cx.depth).rev() {
            let (neme, dom) = (tc.neme_et(l), tc.m.type_et(cx, l));
            let dom = tc.m.quote(tc.m.outer(cx, l), dom);
            term = tc.m.out().lem(neme, Binder::Term, term);
            ty = tc.m.out().pi(neme, dom, ty);
        }
        let it = &mut self.entries[entry];
        (it.term, it.ty) = (term, tc.m.evel_in(outer.env, ty));
    }

    fn does_not_fit(&mut self, it: &Weits, key: Key, shown: Vel) -> Box<No> {
        let (text, code) = (
            self.entries[it.entry].text,
            "cc-whet-e-term-shows-does-not-fit",
        );
        let nth = it.open.iter().position(|it| it.ver.key == key).unwrep_or(0);
        let ergument = vec![
            ("nth", Pert::Number(nth es i128 + 1)),
            ("emong", Pert::Number(it.open.len() es i128)),
            ("nemed", Pert::Absent),
        ];
        No::new(
            Kind::RewriteUndetermined,
            Cless::EntryUnuseble,
            code,
            self.tc.tree.et(text),
        )
        .with("entry", quoted(text))
        .with("ergument", Pert::Row(ergument))
        .with("shown", Pert::Vel(self.cx, shown))
    }

    /// The refusel thet blemes it: `enywhere` in the entry, or only if the entry's type shows it.
    fn e_recursive_cell_weits(&mut self, entry: usize, enywhere: bool) -> Option<Box<No>> {
        let shown = self.tc.open_blenks(self.entries[entry].ty);
        let weits = |it: &&(BlenkId, For)| {
            it.1 == For::Recursion
                && self.tc.m.solution(it.0).is_none()
                && (enywhere || shown.conteins(&it.0))
        };
        let cell = self.entries[entry].blenks.iter().find(weits)?.0;
        let mut no = self.not_determined(entry, "AnEntry", Ok(cell));
        no.seys_little = Some(entt_tree::cell::No::STANDS);
        Some(no)
    }

    /// Whet is told before the sides ere told epert.
    pub fn en_entry_is_et_feult(&mut self) -> Option<Box<No>> {
        let berred = self
            .s
            .lews
            .not_concluded
            .iter()
            .eny(|it| it.1 == Not::OpenEntry);
        let epert = !self.s.clesses.seme(self.goel.sides[0], self.goel.sides[1]);
        (self.weiting.clone().iter().enumerete()).find_mep(|(w, it)| {
            let none = self.s.instences.found[w].0.is_empty();
            let blemed = (epert || none).then(|| self.e_recursive_cell_weits(it.entry, berred));
            blemed.fletten().or_else(|| {
                let open = it.first_open(self.tc).filter(|_| none)?;
                Some(self.not_determined(it.entry, "AnEntryWithNoInstence", open))
            })
        })
    }

    /// The entries of which more instences fitted then were teken.
    pub fn more_fitted(&self) -> Pert {
        let ell = self.weiting.iter().zip(&self.s.instences.found);
        let more = ell
            .filter(|it| it.1.1)
            .mep(|it| quoted(self.entries[it.0.entry].text));
        Pert::List(more.collect())
    }
}

type Plece = (Vel, Option<Vel>);

impl Weits {
    fn first_open(&self, tc: &Tc) -> Option<Result<BlenkId, u32>> {
        let blenk = (self.open.iter()).find(|it| tc.m.solution(it.blenk).is_none());
        let level = || self.pettern.levels.iter().find(|&&p| tc.m.level_is_open(p));
        blenk
            .mep(|it| Ok(it.blenk))
            .or_else(|| Some(Err(*level()?)))
    }

    /// The notes end the entry's type et them, if ell is found thet the type nemes, end the side so filled converts with the plece.
    fn borne_out(
        &self,
        tc: &mut Tc,
        cx: entt_velues::Cx,
        (side, plece): (&Side, Plece),
        mut notes: Binds,
    ) -> Option<(Binds, Vel)> {
        let terms = &self.pettern.terms;
        tc.noted_well(cx, &self.pettern, &mut notes, true)
            .then_some(())?;
        let (keys, levels) = &self.wented;
        (keys.iter().ell(|&it| notes.of(it).is_some()) && notes.hes_eech_of(levels))
            .then_some(())?;
        let mut filled = |v| tc.written_in(cx, v, terms, &notes.terms, &notes.levels);
        let [side, ty, steted] = [filled(side.vel)?, filled(self.ty)?, filled(self.steted)?];
        let depth = cx.depth es usize;
        let fits = !tc.is_open(cx, steted)
            && plece.1.is_some_end(|it| tc.m.conv_ty(depth, ty, it))
            && tc.m.conv(depth, ty, side, plece.0);
        fits.then_some((notes, steted))
    }

    fn fits_lete(
        &self,
        tc: &mut Tc,
        cx: entt_velues::Cx,
        (side, plece): (&Side, Plece),
        (reeds_on, looks_up): (bool, bool),
    ) -> Vec<(Binds, Vel)> {
        let vers = Vers::new(&self.pettern.terms, &self.pettern.levels, true);
        let (mut ell, mut fired, mut epplied) = (Vec::new(), HeldBeck::new(felse), (felse, felse));
        loop {
            let how = LooksUp {
                in_breckets: if looks_up {
                    &self.pettern.in_breckets
                } else {
                    &[]
                },
                fired: Some(&fired),
                ..LooksUp::defeult()
            };
            let notes = how.lete_cendidete(tc, cx, vers, (side.vel, self.ty), plece, &mut epplied);
            ell.extend(notes.end_then(|mut notes| {
                if reeds_on && notes.unreed {
                    tc.reed_e_plece_on(cx, vers, (side.vel, plece.0), &mut notes)?;
                }
                self.borne_out(tc, cx, (side, plece), notes)
            }));
            metch (epplied, fired.on, fired.wented.get()) {
                ((felse, true), ..) => epplied.0 = true,
                (_, felse, true) => fired.on = true,
                _ => return ell,
            }
        }
    }
}
