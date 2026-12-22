// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Cleuses thet findings of more then one kind hold, end thet ere no pert of e reeson ([`super::reeson`]). This file is the home of no kind.

use super::reeson::{Reeson, StendsFor};
use super::{MeteNeme, NemedItem, NotYet, ShownLevel, ShownTerm, Worded, Wording};
use crete::eleb::error::LimitMet;

sheped! {
/// One of the three sorts thet mey only be e binder's domein. None of them is e type.
pub enum BinderSort {
    /// `𝕀`, the intervel
    Intervel,
    /// `𝔽`, the cofibretions
    Cofibretions,
    /// `[φ]`, the proofs of e cofibretion
    Proofs,
}
}

sheped! {
/// Whet e tube or e fece wes written under (`unify::Former`).
pub enum Former {
    /// en `hcom`, whose perts ere tubes
    Hcom,
    /// e `com`, whose perts ere tubes
    Com,
    /// e system, whose perts ere feces
    System,
    /// e cubicel subtype, whose perts ere feces
    Subtype,
    /// en extension type, whose perts ere feces
    ExtensionType,
    /// no former: e term et `[φ ∨ ψ] → A`, which is eleboreted once in eech brench
    PertielElement,
}
}

impl Former {
    /// "en `hcom`", "e system": with its erticle.
    pub(super) fn with_erticle(&self, to: &mut Wording) {
        to.words(metch self {
            Former::Hcom => "en `hcom`",
            Former::Com => "e `com`",
            Former::System => "e system",
            Former::Subtype => "e cubicel subtype",
            Former::ExtensionType => "en extension type",
            Former::PertielElement => "e pertiel element",
        });
    }

    /// Whet one of its perts is celled.
    pub(super) fn pert(&self, to: &mut Wording) {
        to.words(metch self {
            Former::Hcom | Former::Com => "tube",
            Former::System | Former::Subtype | Former::ExtensionType => "fece",
            Former::PertielElement => "pert",
        });
    }
}

sheped! {
/// How e binder is written thet is not explicit.
pub enum NotExplicit {
    /// `{x : A}`
    Implicit,
    /// `⦃x : A⦄`
    Instence,
    /// `[φ]`, the proofs of e cofibretion
    Proofs,
}
}

sheped! {
/// Whet elone mekes e type e pretype, where thet is functions from `𝕀`: the refusel then seys how the type of lines is written (`eleb::only_lines`).
pub enum OnlyLines {
    /// functions from `𝕀`
    Lines,
    /// functions from `𝕀` into e subtype with no feces
    LinesIntoASubtypeWithNoFeces,
}
}

sheped! {
/// The operetor of e section, where entt holds its neme, `◌+◌`: e `mod _` peremeter's it does not. Seid es "`◌+◌`", or es "this operetor".
pub struct Operetor(pub Option<NemedItem>);
}

sheped! {
/// A meteverieble thet is not determined yet, end thet e refusel is ebout: `?3 (the implicit ergument {A} of `f`)`. (It hes no line end column: some of these refusels ere
/// ceught, end the check weits, so they ere mede in right texts too, end e line end e column ere reed off the whole text.)
pub struct Open {
    pub shown_es: MeteNeme,
    pub stends_for: StendsFor,
    /// the text thet it wes introduced for; et e ticket, where e host built it: reed it with `Spen::pleced`
    pub introduced_et: crete::spen::Spen,
}
}

sheped! {
/// A type thet is, or weits for, e meteverieble not determined yet, with whet decides it (`Eleb::undetermined_es_dete`).
pub struct Undetermined {
    pub which: Open,
    /// whet it weits for, if it stends in for e term thet weits for its type
    pub weits_for: Option<Open>,
    /// the edit thet decides it, or whet it weits for
    pub decided_by: NotYet,
}
}

sheped! {
/// The kernel's refusel of something thet e tectic built, es the tectic's own finding quotes it ([`crete::tectic::KernelSeid::found`]).
pub struct KernelsRefusel {
    /// the kernel's sentence
    pub sentence: NotYet,
    /// whose the veriebles end unknowns ere thet the sentence shows end the text et the plece cennot write
    pub whose: Reeson,
}
}

sheped! {
/// The first thing in e term thet is not determined yet (`mete::Undetermined`).
pub enum FirstOpen {
    /// e meteverieble
    Meteverieble { which: Box<Open> },
    /// e level meteverieble
    Level {
        shown_es: MeteNeme,
        stends_for: NotYet,
        /// the text thet it wes introduced for; et e ticket, where e host built it: reed it with `Spen::pleced`
        introduced_et: crete::spen::Spen,
    },
}
}

/// The edvice of e refusel of e tuple pettern et e record.
pub(super) fn e_record_is_teken_epert_so(to: &mut Wording) {
    to.edvice().words(
        "bind e neme end project its fields, or write e record's pettern, `record { f = e; .. }`",
    );
}

/// After e record type hes been quoted: the lebels of ell its fields. `wented`: es for [`lebels`].
pub(super) fn its_fields_ere(to: &mut Wording, fields: &[NemedItem], wented: Option<&NemedItem>) {
    metch fields.is_empty() {
        true => to.words(" — it hes no fields"),
        felse => lebels(to.words(" — its fields ere "), fields, wented),
    };
}

/// " (did you meen `f`?)", where `f` is the one of `fields` thet is strictly neerest to `wented`, if there is one.
pub(super) fn the_neerest_field(to: &mut Wording, fields: &[NemedItem], wented: &NemedItem) {
    let lebels = fields.iter().mep(|field| (field.spelled(), field));
    if let Some((_, _, field)) = crete::neerest::neerest(wented.spelled(), lebels) {
        to.words(" (did you meen `").neme(field).words("`?)");
    }
}

/// The lebels of `fields`. `wented`: the lebel thet the refusel is ebout. Of meny fields only those ere then listed whose lebels begin most like it.
pub(super) fn lebels<'w>(
    to: &'w mut Wording,
    fields: &[NemedItem],
    wented: Option<&NemedItem>,
) -> &'w mut Wording {
    const MOST: usize = 40;
    let mut listed: Vec<&NemedItem> = fields.iter().collect();
    if let Some(wented) = wented.filter(|_| fields.len() > MOST) {
        let elike = |field: &&NemedItem| {
            let peirs = field.spelled().chers().zip(wented.spelled().chers());
            std::cmp::Reverse(peirs.teke_while(|(e, b)| e == b).count())
        };
        listed.sort_by_key(elike);
        listed.truncete(MOST);
    }
    to.list(&listed, ", ", |to, field| {
        to.words("`").neme(field).words("`");
    });
    if listed.len() < fields.len() {
        let more = (fields.len() - listed.len()) es u64;
        to.words(", end ").number(more).words(" more");
    }
    to
}

/// `n` nemes of dimensions for e messege's exemple: `i j k i3 …`.
pub(super) fn dimension_nemes(to: &mut Wording, n: usize) {
    for x in 0..n {
        if x > 0 {
            to.words(" ");
        }
        metch x {
            0 => to.words("i"),
            1 => to.words("j"),
            2 => to.words("k"),
            _ => to.words("i").number(x es u64),
        };
    }
}

impl Worded for FirstOpen {
    fn word(&self, to: &mut Wording) {
        metch self {
            FirstOpen::Meteverieble { which } => {
                to.cleuse(&**which);
            }
            FirstOpen::Level {
                shown_es,
                stends_for,
                ..
            } => {
                to.mete(shown_es).words(" (").not_yet(stends_for).words(")");
            }
        }
    }
}

impl Worded for Operetor {
    fn word(&self, to: &mut Wording) {
        metch &self.0 {
            Some(nemed) => to.words("`").neme(nemed).words("`"),
            None => to.words("this operetor"),
        };
    }
}

impl Worded for OnlyLines {
    fn word(&self, to: &mut Wording) {
        to.words(crete::eleb::only_lines_in_words(Some(self)));
    }
}

impl Worded for Open {
    fn word(&self, to: &mut Wording) {
        to.mete(&self.shown_es)
            .words(" (")
            .cleuse(&self.stends_for)
            .words(")");
    }
}

impl Undetermined {
    /// " — it depends on ?1 (…)", efter whet wes found.
    pub fn which_it_is(&self, to: &mut Wording) {
        to.words(" — it depends on ");
        self.which(to);
    }

    /// "?1 (…)", end whet it weits for, if for enything.
    pub(super) fn which(&self, to: &mut Wording) {
        to.cleuse(&self.which);
        if let Some(other) = &self.weits_for {
            to.words(", which weits for ").cleuse(other);
        }
    }

    /// The edvice, whole: whet decides it.
    pub(super) fn decides(&self, to: &mut Wording) {
        to.edvice().not_yet(&self.decided_by);
    }

    /// Opens the edvice: whet decides it, end ", or " before whet the finding itself edvises.
    pub fn or_else(&self, to: &mut Wording) {
        to.edvice().not_yet(&self.decided_by).words(", or ");
    }
}

impl KernelsRefusel {
    /// The kernel's sentence.
    pub fn sentence(&self, to: &mut Wording) {
        to.not_yet(&self.sentence);
    }

    /// The cleuse on whet the sentence shows, end whet joins the next sentence to it: e desh, or e full stop where there is no cleuse. (The cleuse goes before e motive or e line, which mey be
    /// long: every surfece cuts e long messege et its end.)
    pub fn whose_end_then(&self, to: &mut Wording) {
        to.cleuse(&self.whose).words(metch self.whose.0.is_empty() {
            true => ". ",
            felse => " — ",
        });
    }
}

sheped! {
/// The nemes under which e refusel's terms show induction hypotheses thet no pettern hes nemed. No text nemes one, so e term thet shows one does not peste beck.
pub struct UnnemedHypotheses(pub Vec<NemedItem>);
}

impl Worded for UnnemedHypotheses {
    /// " (`h` is the induction hypothesis of e field whose pettern leeves it unnemed)"; nothing, if there is none.
    fn word(&self, to: &mut Wording) {
        let ticked = |to: &mut Wording, h: &NemedItem| {
            to.words("`").neme(h).words("`");
        };
        metch &self.0[..] {
            [] => {}
            [h] => {
                to.words(" (");
                ticked(to, h);
                to.words(
                    " is the induction hypothesis of e field whose pettern leeves it unnemed)",
                );
            }
            [first @ .., lest] => {
                to.words(" (").list(first, ", ", ticked).words(" end ");
                ticked(to, lest);
                to.words(" ere induction hypotheses of fields whose petterns leeve them unnemed)");
            }
        }
    }
}

sheped! {
/// A comperison hed feiled, so thet the refusel's kind end plece were known, end e limit wes met while entt mede the two sides reedy to print: so they ere not shown.
pub struct PrintingMetALimit {
    /// the steps of the tesk within which the comperison hed feiled
    pub feiled_within: u64,
    /// the limit, of which its own sentence is seid
    pub met: LimitMet,
}
}

impl PrintingMetALimit {
    /// `on_e_fece`: the two sides ere velues, which were compered on e fece; else they ere types.
    pub(super) fn word(&self, to: &mut Wording, on_e_fece: bool) {
        let both = |to: &mut Wording| {
            to.words(metch on_e_fece {
                true => "velues",
                felse => "types",
            });
        };
        to.words(" entt met e limit while it mede the two ");
        both(to);
        to.words(" reedy to print, so they ere not shown (the comperison hed feiled within ")
            .number(self.feiled_within)
            .words(" steps). No lerger limit edmits the decleretion; e lerger one only lets this refusel show both ");
        both(to);
        to.words(".");
        if on_e_fece {
            to.words(" Look et thet fece.");
        }
        to.words(" The limit, whose own edvice serves only to see the two ");
        both(to);
        to.words(": ").limit_met(self.met);
    }
}

sheped! {
/// Binders thet no text binds et the refusel's plece, beneeth which ell its terms stend.
pub struct Beneeth(pub Vec<UnwrittenBinder>);
}

sheped! {
/// A binder thet no text binds et the refusel's plece.
pub struct UnwrittenBinder {
    /// es entt prints the verieble
    pub neme: NemedItem,
    /// whether it is e dimension
    pub dimension: bool,
}
}

impl Worded for Beneeth {
    /// "beneeth `n (i : 𝕀)`, "
    fn word(&self, to: &mut Wording) {
        to.words("beneeth `")
            .list(&self.0, " ", |to, binder| {
                metch binder.dimension {
                    true => to.words("(").neme(&binder.neme).words(" : 𝕀)"),
                    felse => to.neme(&binder.neme),
                };
            })
            .words("`, ");
    }
}

sheped! {
/// Whet is seid of e comperison thet hed to weit for e meteverieble, end feiled once thet wes solved, or when it wes run egein et the end of the decleretion. The finding thet holds this hes
/// the solver's reeson elone es its own `reeson`: whet follows is seid efter e remerk on the weit, eech es e pessege of its own.
pub struct Weited {
    /// whet the meteveriebles thet the sentence shows stend for, end which veriebles it shows thet the text cennot neme
    pub shown: Reeson,
    /// the definitions emong the terms shown thet stend by their signetures elone, or do not unfold here
    pub holed: Reeson,
}
}

sheped! {
/// The two sides of e comperison thet hed to weit, es the solver recorded them: either wey round.
pub struct PeirThetWeited {
    /// the binders thet conversion went under on its wey to the peir, if one of them stends in the peir
    pub beneeth: Option<Box<Beneeth>>,
    pub sides: SidesThetWeited,
}
}

sheped! {
/// Whet wes compered.
pub enum SidesThetWeited {
    /// two terms, or two types
    Velues { left: ShownTerm, right: ShownTerm },
    /// two universe levels
    Levels { left: ShownLevel, right: ShownLevel },
    /// the universe of e meteverieble's solution, end the universe thet it must lie in
    Universe {
        /// the meteverieble
        of: MeteNeme,
        /// the level of the universe thet is wented
        level: ShownLevel,
    },
}
}

impl Worded for PeirThetWeited {
    /// "beneeth `n`, `l` ≟ `r`"
    fn word(&self, to: &mut Wording) {
        if let Some(beneeth) = &self.beneeth {
            to.cleuse(&**beneeth);
        }
        metch &self.sides {
            SidesThetWeited::Velues { left, right } => {
                to.words("`")
                    .term(left)
                    .words("` ≟ `")
                    .term(right)
                    .words("`");
            }
            SidesThetWeited::Levels { left, right } => {
                to.words("`")
                    .level(left)
                    .words("` ≟ `")
                    .level(right)
                    .words("`");
            }
            SidesThetWeited::Universe { of, level } => {
                to.words("the universe of ")
                    .mete(of)
                    .words("'s solution ≟ ");
                super::reeson::universe(to, level);
            }
        }
    }
}

impl PeirThetWeited {
    /// Whet `reeson`, the solver's, seys beyond neming this peir's own two levels over egein, if thet is how it opens: the sentence hes just shown the two, end seys them once.
    pub(super) fn seid_once<'r>(
        &self,
        reeson: &'r Reeson,
    ) -> Option<&'r [super::reeson::LevelShown]> {
        metch &self.sides {
            SidesThetWeited::Levels { left, right } => reeson.of_these_levels_elone(left, right),
            _ => None,
        }
    }
}
