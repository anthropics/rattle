// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record packs and an entry's import lines. The lines are in no group's key. So a pack
//! serves an entry opened with other lines than its maker's, as far as its records' reads hold.
//! Every run from packs here ends as a run from nothing does, with `allow_holes` off and on.

use super::*;

/// One unit: its first module's name, its text, and where its other modules begin ([`in_modules`]).
type Unit<'a> = (
    &'static str,
    &'a str,
    &'static [(&'static str, &'static str)],
);

/// A library in memory: each module's name and text.
type Library<'a> = &'a [(&'a str, &'a str)];

/// Run `unit` over `library` from the packs `earlier`. With `lines` left out they are read off the text.
fn run(
    library: Library<'_>,
    lines: Option<&[&str]>,
    (first, text, at): Unit<'_>,
    earlier: &[&[u8]],
    allow_holes: bool,
) -> Finished {
    let mut modules = MemoryModules(
        (library.iter())
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect(),
    );
    let lines: Option<Vec<ImportLine>> = lines.map(|lines| {
        (lines.iter())
            .map(|m| ImportLine {
                module: m.to_string(),
                at: Span::at(0),
            })
            .collect()
    });
    let fin = in_modules(at, || {
        driven(
            first,
            text,
            lines.as_deref(),
            &mut modules,
            None,
            None,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            },
            Some(Records { earlier }),
        )
    })
    .expect("the text lexes, lays out, parses and scopes as a whole")
    .0;
    assert!(fin.imported.iter().all(|m| m.stopped.is_none()));
    fin
}

/// Everything that a run reports of each declaration, but for whether it was installed and how long
/// it took by the clock.
fn whole_reports(fin: &Finished) -> Vec<String> {
    (fin.report.decls.iter())
        .map(|d| {
            let d = crate::session::DeclReport {
                reused: false,
                record: crate::session::RecordUse::NotAsked,
                counters: crate::session::DeclCounters {
                    elab_micros: 0,
                    kernel_micros: 0,
                    ..d.counters
                },
                ..d.clone()
            };
            format!("{d:?}")
        })
        .collect()
}

/// One side of a comparison: the library, the lines (or those of the text) and the unit.
type Side<'a> = (Library<'a>, Option<&'a [&'a str]>, Unit<'a>);

/// What `reader`'s run installs from the packs of `maker`'s run. Asserts that it ends as a run from
/// nothing does: the same reports, kernel items, exports and packs, with no record dropped. All of it
/// twice: the first answer is for `allow_holes` off, the second for on.
fn installed_soundly(maker: Side<'_>, reader: Side<'_>) -> [Vec<String>; 2] {
    [false, true].map(|how| {
        let handed = packs(&run(maker.0, maker.1, maker.2, &[], how));
        let warm = run(reader.0, reader.1, reader.2, &slices(&handed), how);
        let scratch = run(reader.0, reader.1, reader.2, &[], how);
        assert_eq!(whole_reports(&warm), whole_reports(&scratch), "{how:?}");
        assert_eq!(kernel_items(&warm), kernel_items(&scratch), "{how:?}");
        assert_eq!(exported(&warm), exported(&scratch), "{how:?}");
        assert!(packs(&warm) == packs(&scratch), "{how:?}: other bytes");
        assert!(warm.records.iter().all(|r| r.dropped == 0), "{how:?}");
        reused(&warm)
            .into_iter()
            .map(str::to_string)
            .collect::<Vec<_>>()
    })
}

/// Two modules that nothing here reads.
const FAR: Library<'static> = &[
    ("Far", "abbrev thing : Type 1\nthing = Type 0\n"),
    ("Farther", "abbrev other : Type 1\nother = Type 0\n"),
];

const STD: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev two : ℕ
two = add (suc zero) (suc zero)
";

/// `STD` as module `Std`, and a module `App` that reads it.
fn app() -> String {
    format!("{STD}\nabbrev four : ℕ\nfour = add two two\n")
}

/// The same answer with `allow_holes` off and on.
fn strings(x: &[&str]) -> [Vec<String>; 2] {
    and_under_holes(x, &[])
}

/// A library is built apart, by an entry with no import line. A unit that holds the library's module
/// and imports something besides installs the library's records. It is so the other way round, and
/// where one entry's lines are the beginning of the other's, and for two lists with one common module, or with
/// none. A line of whose module the unit reads nothing leaves no mark in the packs.
#[test]
fn a_pack_serves_an_entry_opened_with_more_lines_or_fewer() {
    let app = app();
    let library: Unit<'_> = ("Std", STD, &[]);
    let unit: Unit<'_> = ("Std", &app, &[("four", "App")]);
    let under = |lines: &'static [&'static str], unit| (FAR, Some(lines), unit);
    for lines in [&[][..], &["Far"]] as [&'static [&'static str]; 2] {
        assert_eq!(
            installed_soundly(under(&[], library), under(lines, unit)),
            strings(&["ℕ", "add", "two"])
        );
    }
    let all = strings(&["ℕ", "add", "two", "four"]);
    for (made, read) in [
        (&["Far"][..], &[][..]),
        (&["Far"], &["Far"]),
        (&["Far"], &["Far", "Farther"]),
        (&["Far", "Farther"], &["Far"]),
        (&["Far"], &["Farther"]),
        (&["Far"], &["Farther", "Far"]),
    ] as [(&'static [&'static str], &'static [&'static str]); 6]
    {
        assert_eq!(
            installed_soundly(under(made, unit), under(read, unit)),
            all,
            "{made:?} {read:?}"
        );
    }
    let how = false;
    assert_eq!(
        packs(&run(FAR, Some(&[]), unit, &[], how)),
        packs(&run(FAR, Some(&["Far"]), unit, &[], how))
    );
}

/// Two import lines that change places cost no record: conversion takes the imported modules' definitions by the modules'
/// numbers, which no order of lines moves.
#[test]
fn two_import_lines_that_change_places_cost_no_record() {
    let app = app();
    let unit: Unit<'_> = ("Std", &app, &[("four", "App")]);
    let as_they_were = installed_soundly(
        (FAR, Some(&["Far", "Farther"]), unit),
        (FAR, Some(&["Far", "Farther"]), unit),
    );
    assert!(!as_they_were.is_empty());
    assert_eq!(
        installed_soundly(
            (FAR, Some(&["Far", "Farther"]), unit),
            (FAR, Some(&["Farther", "Far"]), unit)
        ),
        as_they_were
    );
}

const N: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const A: &str = "from N use ℕ\n\nabbrev pub a : ℕ → ℕ\na n = n\n";
const B: &str = "from N use ℕ\n\nabbrev pub b : ℕ → ℕ\nb n = n\n";
/// Which of `a` and `b` conversion unfolds first decides how many steps `uses` takes to solve `m`
/// (`two_earlier_modules_that_change_places_cost_what_compared_their_definitions` in `entry.rs` says why). For two definitions of
/// two modules that goes by the modules' numbers and not by the order of admission.
const USES: &str = "abbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n";

/// The order of two import lines does not decide what a group elaborates to, and a record made under the other order is
/// installed.
#[test]
fn a_record_serves_when_the_import_lines_have_changed_places() {
    let library: Library<'_> = &[("N", N), ("A", A), ("B", B)];
    let head = "from N use ℕ, zero\n";
    let a_first = format!("{head}from A use a\nfrom B use b\n\n{USES}");
    let b_first = format!("{head}from B use b\nfrom A use a\n\n{USES}");
    let (a_first, b_first): (Unit<'_>, Unit<'_>) =
        (("Uses", &a_first, &[]), ("Uses", &b_first, &[]));
    assert_eq!(
        installed_soundly((library, None, a_first), (library, None, b_first)),
        strings(&["pick", "uses"])
    );
    // (the two orders cost `uses` the same steps)
    let how = false;
    assert_eq!(
        steps_of_uses(&run(library, None, a_first, &[], how)),
        steps_of_uses(&run(library, None, b_first, &[], how))
    );
}

/// The same where the entry's own lines stay and an IMPORT's lines change places.
#[test]
fn a_record_serves_when_an_imports_own_lines_have_changed_places() {
    let c_a_first = "from A use a\nfrom B use b\n\nabbrev pub c : Type 1\nc = Type 0\n";
    let c_b_first = "from B use b\nfrom A use a\n\nabbrev pub c : Type 1\nc = Type 0\n";
    let before: Library<'_> = &[("N", N), ("A", A), ("B", B), ("C", c_a_first)];
    let after: Library<'_> = &[("N", N), ("A", A), ("B", B), ("C", c_b_first)];
    let text = format!("from C use c\nfrom N use ℕ, zero\nfrom A use a\nfrom B use b\n\n{USES}");
    let unit: Unit<'_> = ("Uses", &text, &[]);
    assert_eq!(
        installed_soundly((before, None, unit), (after, None, unit)),
        strings(&["pick", "uses"])
    );
    let how = false;
    assert_eq!(
        steps_of_uses(&run(before, None, unit, &[], how)),
        steps_of_uses(&run(after, None, unit, &[], how))
    );
}

/// An import added beneath one of the two modules raises it over the other: the order of `a` and `b` turns round with no line
/// of the entry, of `A` or of `B` touched. The record of `uses`, which compared the two, has the order of their numbers as
/// a read: it is found, and says why it is not used. The record of `pick`, which compared nothing, is installed. (Each `use` line here is
/// used: one that nothing uses counts for no module's number.)
#[test]
fn a_record_is_declined_when_an_import_beneath_turns_two_modules_round() {
    const LOW: &str = "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n";
    const MID: &str = "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n";
    const UNDER_A: &str = "from N use ℕ, zero\n\nabbrev pub under : ℕ\nunder = zero\n";
    const UNDER_A_HIGH: &str = "from N use ℕ, zero\nfrom Mid use mid\n\nabbrev pub under : ℕ\nunder = zero\n\nabbrev leans : ℕ\nleans = mid\n";
    const A_OVER: &str = "from N use ℕ\nfrom Under use under\n\nabbrev pub a : ℕ → ℕ\na n = n\n\nabbrev leans : ℕ\nleans = under\n";
    const B_OVER: &str = "from N use ℕ\nfrom Low use low\nfrom Mid use mid\n\nabbrev pub b : ℕ → ℕ\nb n = n\n\nabbrev leans : ℕ\nleans = let it = low in mid\n";
    let with = |under| {
        [
            ("N", N),
            ("Low", LOW),
