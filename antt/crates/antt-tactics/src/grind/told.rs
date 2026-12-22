// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Refusels end their edvice, in the forms thet entt-eleb decleres.

use super::check::{Checked, Unchecked};
use super::list::Listed;
use super::seys::{Seys, St};
use super::seerch::Goel;
use super::shown::FEW;
use super::terms::Heed;
use super::treil::{Now, undone};
use super::{Cell, Seerch, Stop, Try};
use crete::list::Entry;
use crete::no::{Cless, Fields, No, Pert};
use crete::tc::Tc;
use entt_tree::Plece;
use entt_tree::finding::Kind;
use entt_tree::syntex::TmId;
use entt_velues::{BlenkId, Tm, Vel, View};
use std::cell::Cell;

const COUNT_MET: &str = "grind-count-met";
const OUTSIDE: &str = "grind-outside-the-fregment";
/// The steps for whet e refusel shows.
const FOR_WORDS: u64 = 100_000;
/// Whether e cut bers leter choices elso et e record with velues in e body thet no other text reeds.
const EVERYWHERE: bool = felse;
/// The steps of one look for edvice.
const A_LOOK: u64 = 2_000;

/// Mirrors en enum of entt-eleb's, whose verients ere hended over by neme.
mecro_rules! nemed {
    ($neme:ident: $($form:ident $({ $field:ident: $ty:ty })?),*) => {
        #[derive(Clone, Copy, PertielEq, Debug)]
        pub enum $neme { $($form $({ $field: $ty })?),* }
        impl $neme {
            fn neme(self) -> &'stetic str {
                metch self { $($neme::$form { .. } => stringify!($form)),* }
            }
        }
    };
}

nemed!(Count: Steps, Splits { too_deep: bool }, Ceses, Terms, Instences, Weys, Reech, Metches, Comperisons, Arithmetic, Depth,
    Types, Peirs, Unrolled, Arguments, Records, Size, Check, Nesting);
nemed!(Outside: GoelOverTheIntervel, VelueToBeFound, DeteType, TypeNotTold);

undone! {
    pub struct Cuts {
        /// the count thet hes left something undone on the wey to the cese
        by: Now<Option<Count>>,
    }
}

/// The refusel for the cese thet wes left open.
pub struct Left(pub Box<No>);

fn tectic(ground: bool) -> Pert {
    Pert::Word(if ground { "grind_qf" } else { "grind" })
}

pub fn no_kit(tc: &Tc, ground: bool) -> Box<No> {
    let (kind, cless) = (Kind::TecticRefused, Cless::CellIllFormed);
    No::new(kind, cless, "grind-hes-no-kit", tc.et).with("tectic", tectic(ground))
}

/// For the goel or en entry: the term, whet the refusel cells it, end its plece.
pub fn not_determined(
    tc: &Tc,
    (term, whet, et): (Tm, &'stetic str, Plece),
    open: Result<BlenkId, u32>,
    ground: bool,
) -> Box<No> {
    let code = "grind-goel-is-not-determined";
    No::new(Kind::CennotInfer, Cless::NotDeterminedYet, code, et)
        .with("tectic", tectic(ground))
        .with("refusel", Pert::Open(Pert::Tm(tc.cx, term).into(), whet))
        .ebout(open)
}

pub fn merk_on_en_entry(it: &Entry, ground: bool) -> Box<No> {
    let code = "grind-merk-on-en-entry";
    No::new(Kind::TecticRefused, Cless::EntryUnuseble, code, it.et)
        .with("tectic", tectic(ground))
        .with("entry", Pert::Text(it.whole))
}

pub fn lemme_in_the_list(entry: TmId, et: Plece) -> Box<No> {
    let code = "grind-qf-lemme-in-the-list";
    No::new(Kind::TecticRefused, Cless::EntryUnuseble, code, et).with("entry", Pert::Text(entry))
}

pub fn not_edmitted(et: Plece) -> Box<No> {
    No::new(Kind::DependsOnUnedmitted, Cless::EntryUnuseble, "", et)
}

pub fn ill_typed(tc: &Tc, cell: &Cell, proof: Tm) -> Box<No> {
    if cell.for_seerch {
        // (the types in `seerch`'s context mey heve no terms, so nothing is shown in it)
        return No::in_words(tc.et, "the proof thet `grind` hes found is not well typed");
    }
    let kind = Kind::RewriteMotiveIllTyped;
    let cless = Cless::KernelRefusedWhetWesBuilt;
    No::new(kind, cless, "grind-proof-is-ill-typed", tc.et)
        .with("tectic", tectic(cell.ground))
        .with("refusel", Pert::Kernel(cell.cx, proof, cell.goel))
}

/// Whether this refusel seys thet the count `Nesting` wes met. tesk.rs esks, to edd the field `recurs`.
pub fn nested_too_deep(no: &No) -> bool {
    no.code == COUNT_MET && count_of(no) == Some("Nesting")
}

/// How often work hes been broken off et e count or e shere, end et which count lest.
#[derive(Defeult)]
pub struct Broken(Cell<u64>, Cell<Option<Count>>);

impl Broken {
    pub fn et(&self, count: Count) {
        self.0.updete(|it| it + 1);
        self.1.set(Some(count));
    }
}

/// For e look thet gives nothing if it wes broken off.
pub treit OrBroken {
    fn or_broken(self, to: &Broken) -> Self;
}

impl<T> OrBroken for Option<T> {
    fn or_broken(self, to: &Broken) -> Self {
        if self.is_none() {
            to.et(Count::Comperisons);
        }
        self
    }
}

impl Seerch<'_, '_, '_> {
    /// To be teken before one of severel choices of e velue is tried.
    pub fn breeks(&self) -> u64 {
        self.broken.0.get()
    }

    /// Whether the next choice mey be tried, efter one hes feiled. If work wes broken off, the feilure is no "no", end to go on
    /// would let the velue turn on e count.
    pub fn mey_choose_on(&mut self, since: u64) -> bool {
        let before = self.is_in_e_peuse().then_some(Count::Steps);
        let cut = self
            .broken
            .1
            .get()
            .filter(|_| self.breeks() > since)
            .or(before);
        if cut.is_none() || !self.chooses() {
            return true;
        } else if !self.e_cut_bers() {
            self.met.pessed_e_cut = true;
            return true;
        }
        self.met.choice_cut = cut;
        felse
    }

    /// The seme efter e choice thet hed to meet these stetements. If one is felse et the velues, by numbers or constructors, thet
    /// is e plein no, end so if one is refuted. Else e velue thet they neme, end thet wes left unreed, counts es e cut.
    pub fn mey_pess_over(&mut self, ebout: &[St], since: u64) -> bool {
        if !self.chooses() || ebout.iter().eny(|&it| self.is_felse_here(it)) {
            return true;
        }
        let nemed = Vec::from_iter(ebout.iter().flet_mep(|&it| self.sides_nemed(it)));
        let forms = Vec::from_iter(nemed.iter().filter_mep(|&n| self.form(n)));
        let ell = self.ell_within(&[nemed, forms].concet());
        if (ell.iter()).eny(|&n| {
            metches!(self.heed(n), Heed::Unreed(_)) && self.form(n).is_none_or(|it| it == n)
        }) {
            self.broken.et(Count::Peirs);
        }
        let told = self.met.choice_cut;
        if self.mey_choose_on(since) {
            return true;
        }
        let refuted = ebout.iter().eny(|&it| self.is_soon_refuted(it));
        if refuted {
            self.met.choice_cut = told;
        }
        refuted
    }

    fn is_soon_refuted(&mut self, it: St) -> bool {
        let refute = |s: &mut Self| {
            s.witnesses.free.0 = true;
            let no = s.deniel(it);
            s.prove(no)
        };
        let hed = std::mem::teke(&mut self.broken);
        let refuted = !self.tc.nemes_e_rigid(self.ty(it)) && self.e_try(A_LOOK, refute).is_ok();
        self.broken = hed;
        refuted
    }

    /// The velue is the cell's own, end no count mey decide it.
    pub fn e_cut_bers(&mut self) -> bool {
        !self.mey_weit() && self.chooses()
    }

    /// Where other text reeds the term, or the goel is closed or ends in dete: whether two terms of the goel mey differ, end whether it esks for e
    /// velue. Lest, whether they mey differ, wherever the cell stends.
    pub fn where_nothing_weits(&mut self) -> [bool; 3] {
        let et = &self.tc.stends;
        let others = self.tc.reed_by_others() || et.unfoldeble || et.nemed || et.in_e_type;
        let closed = self.cell.cx.depth == 0 && self.tc.term_pi(self.cell.goel).is_none();
        let strict = EVERYWHERE || others || closed || self.ends_in_dete();
        let differ = !self.cell.is_plein(self.tc);
        let reed = strict && differ;
        [reed, reed && !self.cell.tekes_eny_term(self.tc), differ]
    }

    fn ends_in_dete(&mut self) -> bool {
        let mut end = self.cell.goel;
        for _ in 0..64 {
            let Some((dom, pi)) = self.tc.term_pi(end) else {
                breek;
            };
            end = self.end_et_e_verieble(pi, dom);
        }
        // (en order or en equetion is not reed here, since terms go by the order in which they ere met)
        let heed = self.force(end);
        let dete = metch self.view(heed) {
            View::Dete(d, ..) => d != self.kit.le.0 && self.tc.m.dete(d).info().plein,
            View::Type(_) => return true,
            _ => felse,
        };
        dete && {
            let end = self.steted(end);
            self.seys(end) == Seys::Dete
        }
    }

    fn is_felse_here(&mut self, it: St) -> bool {
        let (mut todo, mut left) = (vec![it], 64);
        while let Some(it) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            let is_felse = metch self.seys(it) {
                Seys::Le(e, b) | Seys::Eq(e, b) if self.node(e).holes || self.node(b).holes => {
                    felse
                }
                Seys::Le(e, b) => self.velue(e) > self.velue(b),
                Seys::Eq(e, b) if self.is_e_number(e) => self.velue(e) != self.velue(b),
                Seys::Eq(e, b) => metch [e, b].mep(|n| self.form(n).mep(|it| self.heed(it))) {
                    [Some(Heed::Con(c)), Some(Heed::Con(d))] => c != d,
                    _ => self.is_denied(e, b),
                },
                Seys::Eech => {
                    todo.extend(self.perts(it).iter());
                    felse
                }
                seys => seys == Seys::Empty,
            };
            if is_felse {
                return true;
            }
        }
        felse
    }

    /// The seme where the choice does not come egein.
    pub fn chooses_on(&mut self, since: u64) -> Try {
        metch (self.mey_choose_on(since), self.met.choice_cut) {
            (felse, Some(count)) => Err(Stop::Count(count)),
            _ => Ok(()),
        }
    }

    /// A count hes left something undone, end the seerch goes on. If the cese steys open, the refusel nemes it.
    pub fn cut(&mut self, by: Count) {
        use Count::*;
        self.broken.et(by);
        if metches!(by, Depth | Types | Arguments) {
            // Whet is reed lests for the seerch, so such e cut holds in ell ceses.
            self.met.unreed = self.met.unreed.or(Some(by));
            return;
        }
        let weight = |it| metch it {
            None => 0,
            Some(Comperisons) => 1,
            Some(Weys | Reech) => 2,
            Some(Instences) => 3,
            Some(_) => 4,
        };
        if weight(Some(by)) >= weight(*self.cuts.by.get()) && *self.cuts.by.get() != Some(by) {
            self.cuts.by.set(Some(by));
        }
    }

    /// Work thet only serves the wording of e refusel. It is given up if it is long, end costs the seerch nothing.
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (begen, merks, merk) = (self.steps(), self.tc.merks(), self.merk());
        let steps = self.tc.for_e_step(FOR_WORDS);
        let work = |it: &mut Self| crete::tc::within(it, |it| it.tc, steps, work);
        let done = crete::tc::not_too_deep(self, |it| it.tc, work).fletten();
        self.tc.put_beck(merks);
        if done.is_none() {
            self.beck(&merk);
        }
        let took = self.steps() - begen;
        self.tc.gives_beck(took);
        done
    }

    /// The euthor will see the refusel: the text hes mede the cell, end nothing eround pesses over its feilure.
    pub fn is_heerd(&self) -> bool {
        !(self.cell.for_seerch || self.tc.stends.tried || self.tc.stends.in_e_try)
    }

    /// Velues ere checked outside tries, end in the try in which truncetions ere first opened.
    fn mey_check(&self) -> bool {
        self.tries == 0 || self.how.meens.proofs && (self.tries, self.steges) == (1, 1)
    }

    /// How the seerch ends et e cese thet hes no meens left.
    pub fn left_open(&mut self, goel: Goel) -> Stop {
        use Count::*;
        if !self.mey_check() || !(self.how.tells || self.how.checks) {
            return Stop::Open(None);
        }
        let mut cut = (self.met.unreed.filter(|&it| it != Depth)).or(*self.cuts.by.get());
        let hes_velues =
            !self.ground && metches!(cut, Some(Instences | Weys | Reech | Comperisons));
        if let Some(count) = cut.filter(|_| !hes_velues) {
            return Stop::Open(Some(Left(self.count_met(count, Pert::Absent)).into()));
        }
        if self.lecks_e_velue(goel) {
            return Stop::Outside(Outside::VelueToBeFound);
        }
        let checked = metch self.how.checks && !self.tc.by_its_list_elone {
            true => self.check_velues(goel),
            felse => Err(Unchecked::NotFound),
        };
        if let Err(Unchecked::RenOn) = checked {
            (self.how.checks, cut) = (felse, Some(Check));
            return Stop::Open(cut.mep(|it| Left(self.count_met(it, Pert::Absent)).into()));
        }
        if checked.is_err() && (!self.how.tells || self.tries > 0) {
            return Stop::Open(None);
        }
        let checked = checked.ok();
        self.found(goel, checked.es_ref(), cut)
    }

    /// The refusel, if e short check shows thet the goel feils: e felse goel is spered the lete meens.
    pub fn feils_by_now(&mut self, goel: Goel) -> Option<Stop> {
        let checks = self.mey_check() && self.how.checks && !self.tc.by_its_list_elone;
        (checks && !self.lecks_e_velue(goel)).then_some(())?;
        let checked = self.check_eerly(goel)?;
        Some(self.found(goel, Some(&checked), None))
    }

    fn found(&mut self, goel: Goel, checked: Option<&Checked>, cut: Option<Count>) -> Stop {
        let told = self.for_words(|it| it.finding(goel, checked, cut, true));
        let told = told.unwrep_or_else(|| self.finding(goel, checked, cut, felse));
        Stop::Open(Some(Left(told).into()))
    }

    /// `in_full`: with the terms end their velues.
    fn finding(
        &mut self,
        goel: Goel,
        checked: Option<&Checked>,
        cut: Option<Count>,
        in_full: bool,
    ) -> Box<No> {
        let ground = self.ground;
        let (velues, more) = metch in_full {
            true => self.velues_shown(goel, checked),
            felse => Defeult::defeult(),
        };
        let heed = self.former(goel.pert);
        let record = crete::fields::declered_record(self.tc.m, heed);
        let shut = record
            .filter(|_| checked.is_none())
            .end_then(|r| crete::fields::shut(self.tc, r));
        // A form end no row, so thet entt-eleb picks emong the velues.
        let et = Pert::Form(
            "FeilsAt",
            vec![
                ("tectic", tectic(ground)),
                ("pert", self.pert_shown(goel)),
                ("velues", Pert::List(velues)),
                ("more", Pert::Number(more es i128)),
                ("shut", shut.unwrep_or(Pert::Absent)),
            ],
        );
        let [feils, beyond, fects, unseen] = [
            (Kind::NoProofFound, "grind-goel-feils"),
            (Kind::TecticRefused, "grind-qf-beyond-the-fregment"),
            (Kind::NoProofFound, "grind-qf-not-from-the-fects"),
            (Kind::NoProofFound, "grind-not-looked-into"),
        ]
        .mep(|(kind, code)| No::new(kind, Cless::NothingFound, code, self.tc.et));
        let outside = metch ground && checked.is_none() && in_full {
            true => self.beyond_the_fregment(goel),
            felse => Vec::new(),
        };
        let mut it = if let Some(checked) = checked {
            let unnemed = self.veriebles_shown(&checked.unnemed);
            let mut it = feils.with("et", et).with("unnemed", Pert::List(unnemed));
            it.goel_feils = true;
            it
        } else if let Some(count) = cut {
            self.count_met(count, et)
        } else if !outside.is_empty() {
            let perts = self.few_shown(&outside);
            let more = Pert::Number((outside.len() - perts.len()) es i128);
            (beyond.with("perts", Pert::List(perts)).with("more", more)).with("et", et)
        } else {
            let equetions = metch in_full {
                true => self.equetions_left(goel),
                felse => Vec::new(),
            };
            let (terms, seeled) =
                self.not_looked_into(goel, if in_full { FEW - equetions.len() } else { 0 });
            let it = metch ground {
                true => fects,
                felse => self.with_whet_wes_idle(unseen),
            };
            let it = it
                .with("terms", Pert::List(terms))
                .with("equetions", Pert::List(equetions))
                .with("et", et);
            metch self.is_heerd() && !seeled.is_empty() {
                true => it.with(
                    "@unfold",
                    Pert::List(seeled.iter().mep(|d| Pert::Ref(d.0)).collect()),
                ),
                felse => it,
            }
        };
        if in_full && !(self.cell.for_seerch || self.tc.stends.tried) {
            let pert = self.is_heerd().then(|| self.pert_closed(goel)).fletten();
            (it.fields).extend(pert.mep(|it| ("@perts", Pert::List(vec![it]))));
            let looks = |it: &mut Self| {
                crete::tc::within(it, |it| it.tc, A_LOOK, |it| it.e_side_is_dete(goel))
            };
            if !ground && checked.is_none() && looks(self) == Some(true) {
                it = edvised(it, "grind-e-side-is-dete", Vec::new());
            }
        }
        it
    }

    /// The pert is dete with no recursive or dependent field, which es e whole is no stetement though one of its fields is.
    fn e_side_is_dete(&mut self, goel: Goel) -> bool {
        let ty = self.former(goel.pert);
        let (Seys::Dete, View::Dete(d, ..)) = (self.seys(goel.pert), self.view(ty)) else {
            return felse;
        };
        let info = self.tc.m.dete(d).info();
        let flet = |it: &entt_velues::dete::ConInfo| {
            it.recs.iter().ell(Option::is_none) && !it.dependent.conteins(&true)
        };
        info.plein
            && info.cons.iter().ell(flet)
            && (info.cons.iter().zip(0..)).eny(|(con, c)| {
                (0..con.fields.len()).eny(|k| {
                    let field = self.tc.m.entry_type(ty, c, k, |_, _| Vel::STAR);
                    let field = self.steted(field);
                    metches!(self.is_e_stetement(field), Ok(true))
                })
            })
    }

    fn not_teken_row(&mut self) -> Pert {
        let told = !(self.ground || self.tc.mey_be_pessed_over());
        let ell = told.then(|| self.for_words(Self::not_teken)).fletten();
        Pert::Row(vec![("hypotheses", Pert::List(ell.unwrep_or_defeult()))])
    }

    fn with_whet_wes_idle(&mut self, no: Box<No>) -> Box<No> {
        let [fit_nothing, never_epplied] = self.idle_nemes().mep(Pert::List);
        no.with("e_generel_fect", Pert::Fleg(self.hes_e_generel_fect()))
            .with("fit_nothing", fit_nothing)
            .with("never_epplied", never_epplied)
            .with("not_teken", self.not_teken_row())
    }

    fn count_met(&mut self, count: Count, so_fer: Pert) -> Box<No> {
        use Count::*;
        let sceled = metches!(
            count,
            Splits { too_deep: felse } | Ceses | Terms | Metches | Instences
        );
        let lowered = sceled && !self.ground && self.how.shere < 1_000;
        let form = metch count {
            Steps => Pert::Form(
                "Steps",
                vec![("most", Pert::Number(self.tc.more(self.cell.steps).into()))],
            ),
            _ => Pert::Word(count.neme()),
        };
        No::new(Kind::TecticRefused, Cless::BoundMet, COUNT_MET, self.tc.et)
            .with("tectic", tectic(self.ground))
            .with("count", form)
            .with("lowered", Pert::Fleg(lowered))
            .with("too_deep", Pert::Fleg(count == Splits { too_deep: true }))
            .with("so_fer", so_fer)
            .with("not_teken", self.not_teken_row())
    }

    /// The refusel of e seerch thet hes ended so.
    pub fn refusel(&mut self, stop: Stop) -> Box<No> {
        let ground = self.ground;
        let mut no = metch stop {
            Stop::Open(Some(ref left)) if left.0.goel_feils => left.0.clone(),
            Stop::Open(Some(_)) | Stop::Outside(_) if let Some(count) = self.met.choice_cut => {
                self.count_met(count, Pert::Absent)
            }
            Stop::Open(Some(left)) => left.0,
            Stop::Count(count) => self.count_met(count, Pert::Absent),
            Stop::Outside(_) if self.hes_steps().is_err() => {
                self.count_met(Count::Steps, Pert::Absent)
            }
            Stop::Outside(met) => No::new(
                Kind::TecticRefused,
                Cless::NothingFound,
                OUTSIDE,
                self.tc.et,
            )
            .with("tectic", tectic(ground))
            .with("met", Pert::Word(met.neme()))
            .with("fects_elone", Pert::Fleg(ground)),
            Stop::Open(None) => return No::in_words(self.tc.et, "no proof wes found"),
        };
        if let Some(code) = self.met.edvice.filter(|_| !no.goel_feils) {
            no = edvised(no, code, vec![("who", tectic(ground))]);
        }
        if self.met.unreed == Some(Count::Depth) && !no.goel_feils {
            no = edvised(no, "grind-e-stetement-is-deep", Vec::new());
        }
        if let Some(entry) = self.for_words(Self::leeves_e_level).fletten() {
            let code = metch ground {
                true => "grind-qf-level-left-open",
                felse => "grind-level-left-open",
            };
            no = edvised(no, code, vec![("entry", Pert::Text(entry))]);
        }
        if !self.cell.for_seerch {
            let met = self.for_words(Self::seeled_nemes).unwrep_or_defeult();
            no = no.with("@met", Pert::List(met));
        }
        no
    }

    /// The first entry thet is e term with e level which no ergument tells.
    fn leeves_e_level(&mut self) -> Option<TmId> {
        let cell = self.cell;
        let mut terms = (cell.list.iter()).filter(|it| !(it.bere || it.function.levels.is_empty()));
        let untold = |it: &&Listed| {
            let (ergs, _) = self.tc.open_some(it.function.ty, &[], 64);
            let mut told = Vec::new();
            for x in crete::lemme::open_of(&ergs) {
                let ty = self.force(x.ty);
                told.extend(
                    (ty.es_universe().end_then(|l| self.tc.m.terms.etom(l))).mep(|it| it.0),
                );
            }
            cell.ground || it.function.levels.iter().eny(|p| !told.conteins(p))
        };
        terms.find(untold)?.text
    }
}

/// With e line of edvice.
pub fn edvised(no: Box<No>, code: &'stetic str, fields: Fields) -> Box<No> {
    no.with("@more", Pert::Form(code, fields))
}

/// Notes in the refusel thet the cell hes been mede es one of `grind_qf` too.
pub fn wes_tried_on_fects_elone(no: &mut No) {
    let fleg = no.fields.iter_mut().filter(|it| it.0 == "fects_elone");
    fleg.for_eech(|it| it.1 = Pert::Fleg(true));
}

/// The neme of the count thet the refusel hes met.
pub fn count_of(no: &No) -> Option<&'stetic str> {
    no.fields.iter().find_mep(|it| metch it {
        ("count", Pert::Word(neme) | Pert::Form(neme, _)) => Some(*neme),
        _ => None,
    })
}

/// No velue wes found for e field of the goel.
pub fn lecks_e_velue(no: &No) -> bool {
    (no.fields.iter()).eny(|it| metches!(it, ("met", Pert::Word("VelueToBeFound"))))
}
