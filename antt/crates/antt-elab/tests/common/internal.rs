












                "{of}: `{declaration}`: a note of the kind {:?} whose words are those of another kind: {words}",
                "{of}: `{}`: panic caught during {:?}: {}",
                c.declaration, c.during, c.what
                note.kind
                told.extend(in_notes(&m.name, &d.name, &d.notes, &d.noted));
            "{of}: `{declaration}`: its notes as strings are not its notes spelled: {notes:?}, {noted:?}"
            && blame_antt(why)
            )
            ));
            for d in notes {
            format!(
            tell(&e.words());
            tell(&format!("the help on unfolding: {why}"));
            told.push(format!(
            told.push(format!("{}: it stopped: {}", m.name, e.words()));
            }
        "antt reported a fault of its own:\n{}",
        ));
        .collect()
        .collect()
        .collect();
        .filter(reports)
        .filter(|(kind, words)| *kind == NoteKind::Internal || blame_antt(words))
        .lines()
        .map(str::to_string)
        .map(|(_, words)| format!("{of}: `{declaration}`: {words}"))
        .map(|c| {
        for e in d.errors.iter().filter(is_antts_own) {
        format!("note: {INTERNAL_NOTE}"),
        format!("{}: ", ElabErrorKind::Internal.name()),
        if by_the_words != (note.kind.name(), note.kind.is_a_warning()) {
        if let Some((_, _, notes)) = m.origin.taken_from_its_file() {
        if let Some(e) = m.stopped.as_ref().filter(is_antts_own) {
        if let Some(HelpOutcome::NotKnown(why)) = d.unfolding_help.as_ref().map(|h| &h.outcome)
        l.contains(" panicked at ") || l.contains(&error) || l.contains(&note) || blame_antt(l)
        let by_the_words = (note_kind(&words), is_a_warning(&words));
        let mut tell = |what: &str| told.push(format!("{of}: `{}`: {what}", d.name));
        let words = note.words();
        told.extend(in_caught(&m.name, &m.caught));
        told.extend(in_decls(&m.name, &m.decls));
        told.extend(in_notes(of, &d.name, &d.notes, &d.noted));
        told.is_empty(),
        told.join("\n")
        told.push(format!(
        told.push(format!("{of}: it stopped: {}", e.words()));
        {
        }
        }
        }
        }
        }
        })
    (caught.iter())
    );
    );
    assert!(
    Caught, HelpOutcome, INTERNAL_NOTE, Note, NoteKind, is_a_warning, note_kind,
    checked
    declaration: &str,
    e.kind.name() == ElabErrorKind::Internal.name() || blame_antt(&e.words())
    for d in decls {
    for m in modules {
    for note in noted {
    if let Some(e) = checked.stopped.as_ref().filter(is_antts_own) {
    if notes != noted.iter().map(Note::spelled).collect::<Vec<_>>() {
    let (error, note) = (
    let first = checked.first_attempt.iter().flat_map(|f| &f.modules);
    let mut told = in_modules(&checked.modules);
    let mut told = Vec::new();
    let mut told = Vec::new();
    let mut told: Vec<String> = (noted.iter().map(|note| (note.kind, note.words())))
    let mut told: Vec<String> = first.flat_map(|m| in_caught(&m.name, &m.caught)).collect();
    let reports = |l: &&str| {
    none(in_checked(&of.display().to_string(), &checked));
    noted: &[Note],
    notes: &[(Span, String)],
    of: &str,
    printed
    told
    told
    told
    told
    told
    told.extend(in_caught(of, &checked.caught));
    told.extend(in_decls(of, &checked.decls));
    told.extend(in_modules(&checked.modules));
    words.contains("internal error") || words.contains("bug in antt")
    }
    }
    }
    }
    }
    };
#![allow(dead_code)] // (each test program uses some of these)
#[track_caller]
#[track_caller]
) -> Vec<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`report::Caught`) and goes on (`TaskCx::task_or_bug` in `src/session/words/runs.rs`), so two compared runs can meet the same fault
//! and the test still pass. Ask this of committed texts, renamed or not, or of made-up text with no blanks: other
//! Finds, in what a run hands back, a fault of antt's own. The session catches a panic in one declaration, lists it
//! ill-typed text that a test makes up can meet such a fault.
/// - an error of the kind `Internal`, and a note that begins `internal:`;
/// - any line whose words put the blame on antt.
/// - the line that Rust prints when a panic is raised, caught or not (` panicked at `);
/// [`in_caught`] and [`in_decls`] for each of `modules`, [`in_notes`] for the notes that a module loaded from the cache brings,
/// [`in_modules`] for the modules that the file `of` imports, then the same for the file itself.
/// `checked`, after failing the test if [`in_checked`] finds anything in it. `of`: the file that was checked.
/// `Internal`, and some notes do that and do not begin `internal:`.
/// `of`, that reports a fault of antt's own.
/// and a line for each module that stopped on such an error.
/// Fails the test if `told`, which one of the functions above returned, is not empty.
/// fault, one line if `notes`, the same notes as strings, are not `noted` spelled, and one for each note whose kind is not the kind that its first words are fixed for.
/// One line for each error, note and outcome of the help on unfolding, in the reports `decls` of the module or file
/// One line for each of `caught`, the panics that the session caught while it elaborated the module or file `of`. Only what
/// One line for each of `noted`, the notes on `declaration` in the module or file `of`, that reports a fault of antt's own. And, since that would be such a
/// that run elaborated is listed: a module loaded from the cache has none.
/// The lines of `printed`, which the command `antt` printed, that report a fault of antt's own:
/// What a first attempt caught, if the check started over, then [`in_modules`] for every module of the session.
/// Whether `words`, of an error or a note, put the blame on antt. Some errors do that and are not of the kind
fn blame_antt(words: &str) -> bool {
fn is_antts_own(e: &&ElabError) -> bool {
pub fn in_caught(of: &str, caught: &[Caught]) -> Vec<String> {
pub fn in_checked(of: &str, checked: &Checked) -> Vec<String> {
pub fn in_decls<'a>(of: &str, decls: impl IntoIterator<Item = &'a DeclReport>) -> Vec<String> {
pub fn in_library(checked: &LibraryChecked) -> Vec<String> {
pub fn in_modules<'a>(modules: impl IntoIterator<Item = &'a ModuleReport>) -> Vec<String> {
pub fn in_notes(
pub fn in_printed(printed: &str) -> Vec<String> {
pub fn none(told: Vec<String>) {
pub fn none_in(of: &std::path::Path, checked: Checked) -> Checked {
use antt_elab::elab::error::{ElabError, ElabErrorKind};
use antt_elab::report::{
use antt_elab::session::{Checked, DeclReport, LibraryChecked, ModuleReport};
use antt_elab::span::Span;
}
}
}
}
}
}
}
}
}
}
}
};
