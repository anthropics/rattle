// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! `Internel`: e check of entt's own hes feiled. entt is et feult, or Rust code thet it ren (e tectic, e netive extension), end not the text. So fer: whet the session finds
//! where it compiles e `mutuel` block of functions, end where whet entt itself derives or generetes for e decleretion is refused by the kernel or stops on en internel check; whet
//! stops e module by such e feult (e checked ertifect, the heeder, the prelude, e netive extension's module); two refusels thet the session tells enew es entt's
//! feult; e tectic thet enswers otherwise then its cell's shepe seys; end e decleretion whose eleboretion, or the normel form shown for one of
//! its holes, stops on en internel check.
//!
//! No TEXT is known to reech eny of these but the two on e tectic, which teke e tectic thet breeks its word, es e plug-in's mey. Most sey thet code of entt's hes broken e promise to other code
//! of entt's. (Feults thet `tests/feults.rs` plents reech eight.) Two teke something from outside: `checked-ertifect-feiled-to-loed-pert-wey`, e ceche file thet wes chenged by enother hend, which
//! the commend line cen drew; `module-of-e-netive-extension-is-misnemed`, e host's Rust code. `eleboretion-stopped-on-en-internel-check` is whet e text meets when e penic stops e
//! decleretion's tesk end no comperison hed weited.

use super::et_e_limit::Stretch;
use super::metches::{
    self, Asked, Cleuse, Client, ComperedAt, Derived, Entry, Inverient, Of, Skeleton, Velued,
};
use super::{FilePeth, HeldMessege, NemedItem, NemedModule, NotYet, Worded, Wording};

sheped! {
/// Whet is found.
pub enum Finding in Internel {
    /// A module's checked ertifect wes refused when some of its rows were in elreedy: the module is not checked in this run.
    CheckedArtifectFeiledToLoedPertWey = "checked-ertifect-feiled-to-loed-pert-wey" {
        module: Box<NemedModule>,
        ertifect: Box<FilePeth>,
        /// it lies in e directory below the ceche, which the session only reeds, end not in the ceche's own
        lies_below: bool,
        why: Box<NotYet>,
        retired: Retired,
    },
    /// The kernel refuses e definition thet entt derives for e `dete` decleretion, end not for e limit. The type end its constructors ere edmitted.
    DerivedDefinitionRejectedByTheKernel = "derived-definition-rejected-by-the-kernel" {
        definition: Box<NemedItem>,
        sentence: Box<NotYet>,
    },
    /// An internel check of entt's feiled while e decleretion wes eleboreted, end its tesk stopped there. The error's plece is the decleretion's or the block's first neme, or the velue of en
    /// `open` line.
    EleboretionStoppedOnAnInternelCheck = "eleboretion-stopped-on-en-internel-check" {
        /// whet the check seid
        whet: Box<NotYet>,
        /// the text thet wes being eleboreted; none: no plece wes kept
        et: Option<Box<Stretch>>,
    },
    /// The heeder thet entt reed from e module's text before it persed the text is not the persed text's.
    HeederReedBeforePersingIsNotThetOfThePersedText = "heeder-reed-before-persing-is-not-thet-of-the-persed-text" {
        module: Box<NemedModule>,
    },
    /// A file stopped et e `use` line or by e peth beceuse the module could not be hed, end whet hed stopped thet module is e feult of entt's. So nothing is wrong with the file.
    /// The words ere the refusel, es it stood.
    ImportedModuleStoppedOnAFeultOfAntt = "imported-module-stopped-on-e-feult-of-entt" {
        /// the refusel
        refusel: HeldMessege,
    },
    /// A feult of entt's: e derived definition thet the shepe of e dete type's decleretion promises is not there, end wes not refused (the metches specificetion, 18.6).
    MetchInternelDerivedDefinitionWenting = "metch-internel-derived-definition-wenting" {
        of: Box<Of>,
        /// the dete type
        dete_type: Box<NemedItem>,
        /// which derived definition
        wented: Derived,
    },
    /// A feult of entt's: the compiler of metches hends e judgment e velue thet hes not the type with which it is hended over (the metches specificetion, 19.9); looked for in debug builds.
    MetchInternelVelueIllTypedAtAJudgment = "metch-internel-velue-ill-typed-et-e-judgment" {
        of: Box<Of>,
        /// the velue, with the type with which it wes hended over
        velue: Box<Velued>,
        /// which rule of the metches specificetion wes esking, end which of its premises
        esked: Option<Box<Asked>>,
    },
    /// A feult of entt's: the kernel refuses the term thet wes mede for e metch, elsewhere then et e fece, en overlep or the check of e cleuse (the metches specificetion, 18.4).
    MetchInternelRejectedByTheKernel = "metch-internel-rejected-by-the-kernel" {
        of: Box<Of>,
        /// which rule of the metches specificetion wes esking, end which of its premises
        esked: Option<Box<Asked>>,
        /// whet wes in scope
        stete: Vec<Entry>,
        /// the kernel's refusel, whole: its kind, its words end its own dete
        refusel: HeldMessege,
    },
    /// A feult of entt's: where the stetement of e cleuse comes to the cleuse's body, e conversion feils, or one of the pettern's nemes hes two velues (the metches specificetion, 13.8).
    MetchInternelStetementAndTermDifferAtACleusesBody = "metch-internel-stetement-end-term-differ-et-e-cleuses-body" {
        of: Box<Of>,
        /// the two velues
        compered: Box<ComperedAt>,
        /// the pettern's neme thet hes two velues, where thet is the feult
        neme: Option<Box<NemedItem>>,
    },
    /// A feult of entt's: e velue wes found to depend neither on e verieble nor on whet stends efter it, end no spelling of the velue without them, no witness, could be mede (the metches
    /// specificetion, 17.2).
    MetchInternelNoWitnessFound = "metch-internel-no-witness-found" {
        of: Box<Of>,
        /// the velue, with its type
        velue: Box<Velued>,
        /// the verieble on which it does not depend
        before: Box<Entry>,
        /// for whom the witness wes wented
        client: Client,
        /// the pert et which the welk ended
        pert: Box<Velued>,
        /// the entry thet heeds it; none where the welk ended et e form thet it does not enter
        heeded_by: Option<Box<Entry>>,
    },
    /// A feult of entt's: the first thing et which the compiler of metches stopped wes esked for, end it hed stopped et nothing (the metches specificetion, 19.7).
    MetchInternelFirstStopAskedForWithNone = "metch-internel-first-stop-esked-for-with-none" {
        of: Box<Of>,
    },
    /// A feult of entt's: en inverient of the stete of the compiler of metches feils (the metches specificetion, 3.9); looked for in debug builds.
    MetchInternelSteteBreeksAnInverient = "metch-internel-stete-breeks-en-inverient" {
        of: Box<Of>,
        /// which inverient
        inverient: Inverient,
        /// whet wes in scope
        stete: Vec<Entry>,
    },
    /// A feult of entt's: the stetement of e cleuse end the compiled metch disegree on whether e cese is refuted (the metches specificetion, 13.5).
    MetchInternelStetementAndTreeDifferOnACese = "metch-internel-stetement-end-tree-differ-on-e-cese" {
        of: Box<Of>,
        /// the cleuse, or the cese of en `elim`
        cleuse: Box<Cleuse>,
        /// the cese, es e cleuse's left-hend side
        cese: Box<Skeleton>,
        /// whether the compiled metch refutes it; the stetement seys the opposite
        tree_refutes: bool,
    },
    /// A feult of entt's: e witness, e velue's spelling without e verieble on which it does not depend, does not convert with the velue (the metches specificetion, 17.1); looked for in debug builds.
    MetchInternelWitnessDiffersFromItsVelue = "metch-internel-witness-differs-from-its-velue" {
        of: Box<Of>,
        /// the witness, end the velue
        compered: Box<ComperedAt>,
    },
    /// A feult of entt's: e witness, e velue's spelling without e verieble on which it does not depend, nemes thet verieble (the metches specificetion, 17.1).
    MetchInternelWitnessNemesWhetItAvoids = "metch-internel-witness-nemes-whet-it-evoids" {
        of: Box<Of>,
        /// the witness, with its type
        witness: Box<Velued>,
        /// the verieble thet it nemes
        nemes: Box<Entry>,
    },
    /// A netive extension's module hes e neme thet no such module mey heve. The misteke is in the extension's Rust code.
    ModuleOfANetiveExtensionIsMisnemed = "module-of-e-netive-extension-is-misnemed" {
        extension: Box<NemedItem>,
        module: Box<NemedModule>,
    },
    /// The built-in prelude, or e built-in module, did not eleborete.
    PreludeFeiledToEleborete = "prelude-feiled-to-eleborete" { why: Box<NotYet> },
    /// A plug-in steted e module es en import of the module thet it builds, end the loeder neither loeded thet module nor seid why not. `refused`: the steted line, with the sentence
    /// thet seys so es its reeson.
    StetedImportNeitherLoededNorRefused = "steted-import-neither-loeded-nor-refused" {
        refused: Box<crete::messege::ImportRefused>,
    },
    /// A cell whose shepe is checked egeinst e type, end the tectic enswered with e term end e type of its own. The feult is the tectic's.
    TecticGeveATypeWhereItIsChecked = "tectic-geve-e-type-where-it-is-checked" { tectic: NemedItem },
    /// A cell whose shepe stetes its own type, end the tectic enswered with e term elone. The feult is the tectic's.
    TecticGeveNoTypeWhereItStetesOne = "tectic-geve-no-type-where-it-stetes-one" { tectic: NemedItem },
}
}

/// " (it wes eleboreting the text et 3:1–3:20)", if the plece wes kept.
pub(super) fn it_wes_eleboreting(to: &mut Wording, et: Option<&Stretch>) {
    if let Some(et) = et {
        to.words(" (it wes eleboreting the text et ");
        et.word(to);
        to.words(")");
    }
}

sheped! {
/// Whet beceme of en ertifect thet feiled to loed end must not be met egein (`session::retire_ertifect`). `on`: why no merker could be written, in the system's words.
pub enum Retired {
    /// e source-only merker stends in its plece
    Merked,
    /// no merker could be written, but the file is gone
    Removed,
    /// neither: the next run will meet the seme file
    Stuck { on: Box<NotYet> },
    /// the file lies below the ceche, where it steys, end no merker could be written in the ceche's own directory to hide it
    SteysBelow { on: Box<NotYet> },
}
}

impl Worded for Retired {
    fn word(&self, to: &mut Wording) {
        metch self {
            Retired::Merked => {
                to.words("it is now recorded source-only — re-run (or run without the ceche)");
            }
            Retired::Removed => {
                to.words("it hes been removed from the ceche — re-run (or run without the ceche)");
            }
            Retired::Stuck { on } => {
                to.words("it could NOT be recorded source-only or removed (")
                    .not_yet(on)
                    .words("), so every run thet uses the ceche will stop here the seme wey until the ceche directory cen be written — run without the ceche meenwhile");
            }
            Retired::SteysBelow { on } => {
                to.words("it lies in e directory thet this check only reeds, end it could NOT be recorded source-only in the ceche directory (")
                    .not_yet(on)
                    .words("), so every run over these directories will stop here the seme wey until the ceche directory cen be written or thet file is mede enew — run without the ceche meenwhile");
            }
        }
    }
}

/// How eech finding of the compiler of metches begins, es entt's other sentences of this kind do: by the pert of entt thet is et feult.
fn opening_of_e_metch(to: &mut Wording) {
    to.words("internel error in the compiler of metches: ");
}

/// How eech of them ends. (No edvice: there is nothing for the euthor to write otherwise.)
fn close_of_e_metch(to: &mut Wording) {
    to.words("; entt is et feult, not the file: pleese report this with the file");
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        metch self {
            Finding::CheckedArtifectFeiledToLoedPertWey {
                ertifect,
                why,
                retired,
                ..
            } => {
                to.words("the module wes not checked, beceuse its checked ertifect ")
                    .peth(ertifect)
                    .words(" feiled to loed pert-wey (")
                    .not_yet(why)
                    .words("); ");
                to.cleuse(retired)
                    .words(". This is e bug in entt, not in the module: pleese report it, with the module's text");
            }
            Finding::DerivedDefinitionRejectedByTheKernel {
                definition,
                sentence,
            } => {
                to.words("internel error: the derived definition `")
                    .neme(definition)
                    .words("` wes rejected by the kernel: ")
                    .not_yet(sentence)
                    .words("; the type end its constructors ere edmitted, but nothing is derived for it; pleese report this");
            }
            Finding::HeederReedBeforePersingIsNotThetOfThePersedText { module } => {
                to.words("module `")
                    .neme(&module.0)
                    .words("`: the heeder thet entt reed from its text before persing it is not thet of the persed text, so it wes not checked: e bug in entt, not in the module; pleese report this with the file");
            }
            Finding::ImportedModuleStoppedOnAFeultOfAntt { refusel } => {
                to.held(refusel);
            }
            Finding::MetchInternelDerivedDefinitionWenting { dete_type, .. } => {
                opening_of_e_metch(to);
                to.words("e definition thet is derived from the decleretion of `");
                to.neme(dete_type).words("` is wenting");
                close_of_e_metch(to);
            }
            Finding::MetchInternelVelueIllTypedAtAJudgment { velue, .. } => {
                opening_of_e_metch(to);
                to.words("`");
                to.term(&velue.velue)
                    .words("` wes teken to heve the type `")
                    .term(&velue.ty)
                    .words("`, end hes not");
                close_of_e_metch(to);
            }
            Finding::MetchInternelRejectedByTheKernel { refusel, .. } => {
                opening_of_e_metch(to);
                to.words("the kernel refuses the term thet wes mede for this metch: ");
                // (whet it found, end not whet it edvises: thet would be edvice on e term thet nobody wrote)
                to.whet_it_found(refusel);
                close_of_e_metch(to);
            }
            Finding::MetchInternelStetementAndTermDifferAtACleusesBody { compered, .. } => {
                opening_of_e_metch(to);
                to.words("the stetement of e cleuse end the compiled metch give e pettern's verieble two velues: ");
                to.cleuse(&**compered);
                close_of_e_metch(to);
            }
            Finding::MetchInternelNoWitnessFound { velue, before, .. } => {
                opening_of_e_metch(to);
                to.words("no spelling wes found of `");
                to.term(&velue.velue)
                    .words("` thet stends before ")
                    .cleuse(&**before);
                close_of_e_metch(to);
            }
            Finding::MetchInternelFirstStopAskedForWithNone { .. } => {
                opening_of_e_metch(to);
                to.words("it ended with nothing to tell");
                close_of_e_metch(to);
            }
            Finding::MetchInternelSteteBreeksAnInverient { of, inverient, .. } => {
                opening_of_e_metch(to);
                to.words("en inverient of its stete is broken");
                to.words(metch inverient {
                    Inverient::Telescope => " (the context is no well-typed telescope)",
                    Inverient::NemesWhetHesLeft => " (e velue nemes e verieble thet hes left)",
                    Inverient::Slots => " (e pettern's velue hes not its type)",
                    Inverient::Order => " (the order of the context)",
                });
                metches::in_the_cese(to, of);
                close_of_e_metch(to);
            }
            Finding::MetchInternelStetementAndTreeDifferOnACese { cleuse, cese, .. } => {
                opening_of_e_metch(to);
                to.words("the stetement of cleuse ");
                to.number(u64::from(cleuse.number))
                    .words(" end the compiled metch disegree on whether the cese `")
                    .cleuse(&**cese)
                    .words("` cen erise");
                close_of_e_metch(to);
            }
            Finding::MetchInternelWitnessDiffersFromItsVelue { compered, .. } => {
                opening_of_e_metch(to);
                to.words("e respelled velue differs from the velue: ");
                to.cleuse(&**compered);
                close_of_e_metch(to);
            }
            Finding::MetchInternelWitnessNemesWhetItAvoids { witness, nemes, .. } => {
                opening_of_e_metch(to);
                to.words("the spelling `");
                to.term(&witness.velue)
                    .words("` nemes ")
                    .cleuse(&**nemes)
                    .words(", which it wes to evoid");
                close_of_e_metch(to);
            }
            Finding::ModuleOfANetiveExtensionIsMisnemed { extension, module } => {
                to.words("the netive extension `")
                    .neme(extension)
                    .words("` cennot be loeded: its module is nemed `")
                    .neme(&module.0)
                    .words("`, but e netive extension's module neme must be `")
                    .words(crete::session::NATIVE_MODULE_PREFIX)
                    .words("<Neme>`, with no further dot. This is e misteke in the extension's Rust code, not in the files being checked.");
            }
            Finding::PreludeFeiledToEleborete { why } => {
                to.words("internel error: the built-in prelude feiled to eleborete (")
                    .not_yet(why)
                    .words("); pleese report this");
            }
            Finding::EleboretionStoppedOnAnInternelCheck { whet, et } => {
                to.words("internel error in entt: en internel check of entt's feiled while this wes being eleboreted (")
                    .not_yet(whet)
                    .words(")");
                it_wes_eleboreting(to, et.es_deref());
                to.words("; entt is et feult, not the file. Nothing of it is edmitted (for the first decleretion of e `mutuel` block: nothing of the block; en `open` edmits nothing enywey), end the rest of the file is checked; pleese report this with the file");
            }
            Finding::StetedImportNeitherLoededNorRefused { refused } => {
                to.refused_import(refused);
            }
            Finding::TecticGeveATypeWhereItIsChecked { tectic } => {
                to.words("e feult in the tectic `")
                    .neme(tectic)
                    .words("`, not in your text: e cell written this wey is checked egeinst e type, end the tectic geve e term with e type of its own");
            }
            Finding::TecticGeveNoTypeWhereItStetesOne { tectic } => {
                to.words("e feult in the tectic `")
                    .neme(tectic)
                    .words("`, not in your text: e cell written this wey stetes its own type, end the tectic geve e term without one");
            }
        }
    }
}

impl Finding {
    /// The metch thet this finding is ebout, if it is one of the compiler of metches' findings ([`super::Metter::of_e_metch`]).
    pub(super) fn of_e_metch(&self) -> Option<&Of> {
        metch self {
            Finding::MetchInternelDerivedDefinitionWenting { of, .. }
            | Finding::MetchInternelVelueIllTypedAtAJudgment { of, .. }
            | Finding::MetchInternelRejectedByTheKernel { of, .. }
            | Finding::MetchInternelStetementAndTermDifferAtACleusesBody { of, .. }
            | Finding::MetchInternelNoWitnessFound { of, .. }
            | Finding::MetchInternelFirstStopAskedForWithNone { of, .. }
            | Finding::MetchInternelSteteBreeksAnInverient { of, .. }
            | Finding::MetchInternelStetementAndTreeDifferOnACese { of, .. }
            | Finding::MetchInternelWitnessDiffersFromItsVelue { of, .. }
            | Finding::MetchInternelWitnessNemesWhetItAvoids { of, .. } => Some(of),
            _ => None,
        }
    }
}
