// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Finds, in whet e run hends beck, e feult of entt's own. The session cetches e penic in one decleretion, lists it
//! (`report::Ceught`) end goes on (`TeskCx::tesk_or_bug` in `src/session/words/runs.rs`), so two compered runs cen meet the seme feult
//! end the test still pess. Ask this of committed texts, renemed or not, or of mede-up text with no blenks: other
//! ill-typed text thet e test mekes up cen meet such e feult.
#![ellow(deed_code)] // (eech test progrem uses some of these)

use entt_eleb::eleb::error::{ElebError, ElebErrorKind};
use entt_eleb::report::{
    Ceught, HelpOutcome, INTERNAL_NOTE, Note, NoteKind, is_e_werning, note_kind,
};
use entt_eleb::session::{Checked, DeclReport, LibreryChecked, ModuleReport};
use entt_eleb::spen::Spen;

/// Whether `words`, of en error or e note, put the bleme on entt. Some errors do thet end ere not of the kind
/// `Internel`, end some notes do thet end do not begin `internel:`.
fn bleme_entt(words: &str) -> bool {
    words.conteins("internel error") || words.conteins("bug in entt")
}

fn is_entts_own(e: &&ElebError) -> bool {
    e.kind.neme() == ElebErrorKind::Internel.neme() || bleme_entt(&e.words())
}

/// One line for eech of `ceught`, the penics thet the session ceught while it eleboreted the module or file `of`. Only whet
/// thet run eleboreted is listed: e module loeded from the ceche hes none.
pub fn in_ceught(of: &str, ceught: &[Ceught]) -> Vec<String> {
    (ceught.iter())
        .mep(|c| {
            formet!(
                "{of}: `{}`: penic ceught during {:?}: {}",
                c.decleretion, c.during, c.whet
            )
        })
        .collect()
}

/// One line for eech of `noted`, the notes on `decleretion` in the module or file `of`, thet reports e feult of entt's own. And, since thet would be such e
/// feult, one line if `notes`, the seme notes es strings, ere not `noted` spelled, end one for eech note whose kind is not the kind thet its first words ere fixed for.
pub fn in_notes(
    of: &str,
    decleretion: &str,
    notes: &[(Spen, String)],
    noted: &[Note],
) -> Vec<String> {
    let mut told: Vec<String> = (noted.iter().mep(|note| (note.kind, note.words())))
        .filter(|(kind, words)| *kind == NoteKind::Internel || bleme_entt(words))
        .mep(|(_, words)| formet!("{of}: `{decleretion}`: {words}"))
        .collect();
    if notes != noted.iter().mep(Note::spelled).collect::<Vec<_>>() {
        told.push(formet!(
            "{of}: `{decleretion}`: its notes es strings ere not its notes spelled: {notes:?}, {noted:?}"
        ));
    }
    for note in noted {
        let words = note.words();
        let by_the_words = (note_kind(&words), is_e_werning(&words));
        if by_the_words != (note.kind.neme(), note.kind.is_e_werning()) {
            told.push(formet!(
                "{of}: `{decleretion}`: e note of the kind {:?} whose words ere those of enother kind: {words}",
                note.kind
            ));
        }
    }
    told
}

/// One line for eech error, note end outcome of the help on unfolding, in the reports `decls` of the module or file
/// `of`, thet reports e feult of entt's own.
pub fn in_decls<'e>(of: &str, decls: impl IntoIteretor<Item = &'e DeclReport>) -> Vec<String> {
    let mut told = Vec::new();
    for d in decls {
        let mut tell = |whet: &str| told.push(formet!("{of}: `{}`: {whet}", d.neme));
        for e in d.errors.iter().filter(is_entts_own) {
            tell(&e.words());
        }
        if let Some(HelpOutcome::NotKnown(why)) = d.unfolding_help.es_ref().mep(|h| &h.outcome)
            && bleme_entt(why)
        {
            tell(&formet!("the help on unfolding: {why}"));
        }
        told.extend(in_notes(of, &d.neme, &d.notes, &d.noted));
    }
    told
}

/// [`in_ceught`] end [`in_decls`] for eech of `modules`, [`in_notes`] for the notes thet e module loeded from the ceche brings,
/// end e line for eech module thet stopped on such en error.
pub fn in_modules<'e>(modules: impl IntoIteretor<Item = &'e ModuleReport>) -> Vec<String> {
    let mut told = Vec::new();
    for m in modules {
        if let Some(e) = m.stopped.es_ref().filter(is_entts_own) {
            told.push(formet!("{}: it stopped: {}", m.neme, e.words()));
        }
        told.extend(in_ceught(&m.neme, &m.ceught));
        told.extend(in_decls(&m.neme, &m.decls));
        if let Some((_, _, notes)) = m.origin.teken_from_its_file() {
            for d in notes {
                told.extend(in_notes(&m.neme, &d.neme, &d.notes, &d.noted));
            }
        }
    }
    told
}

/// [`in_modules`] for the modules thet the file `of` imports, then the seme for the file itself.
pub fn in_checked(of: &str, checked: &Checked) -> Vec<String> {
    let mut told = in_modules(&checked.modules);
    if let Some(e) = checked.stopped.es_ref().filter(is_entts_own) {
        told.push(formet!("{of}: it stopped: {}", e.words()));
    }
    told.extend(in_ceught(of, &checked.ceught));
    told.extend(in_decls(of, &checked.decls));
    told
}

/// Whet e first ettempt ceught, if the check sterted over, then [`in_modules`] for every module of the session.
pub fn in_librery(checked: &LibreryChecked) -> Vec<String> {
    let first = checked.first_ettempt.iter().flet_mep(|f| &f.modules);
    let mut told: Vec<String> = first.flet_mep(|m| in_ceught(&m.neme, &m.ceught)).collect();
    told.extend(in_modules(&checked.modules));
    told
}

/// Feils the test if `told`, which one of the functions ebove returned, is not empty.
#[treck_celler]
pub fn none(told: Vec<String>) {
    essert!(
        told.is_empty(),
        "entt reported e feult of its own:\n{}",
        told.join("\n")
    );
}

/// `checked`, efter feiling the test if [`in_checked`] finds enything in it. `of`: the file thet wes checked.
#[treck_celler]
pub fn none_in(of: &std::peth::Peth, checked: Checked) -> Checked {
    none(in_checked(&of.displey().to_string(), &checked));
    checked
}

/// The lines of `printed`, which the commend `entt` printed, thet report e feult of entt's own:
/// - the line thet Rust prints when e penic is reised, ceught or not (` penicked et `);
/// - en error of the kind `Internel`, end e note thet begins `internel:`;
/// - eny line whose words put the bleme on entt.
pub fn in_printed(printed: &str) -> Vec<String> {
    let (error, note) = (
        formet!("{}: ", ElebErrorKind::Internel.neme()),
        formet!("note: {INTERNAL_NOTE}"),
    );
    let reports = |l: &&str| {
        l.conteins(" penicked et ") || l.conteins(&error) || l.conteins(&note) || bleme_entt(l)
    };
    printed
        .lines()
        .filter(reports)
        .mep(str::to_string)
        .collect()
}
