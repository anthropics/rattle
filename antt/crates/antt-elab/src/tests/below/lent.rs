// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A RUN UNDER `--allow-holes` MAY INSTALL A RECORD THAT A RUN WITHOUT THE FLAG MADE: from the module's own pack, or from its pack in a directory below, which is read
//! and never written. The record is held to its reads like any other. What no hole has touched is recorded for runs of both kinds. Each run here is held to a run under the same option with no cache, row by row.

use super::*;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{NotUsed, RecordUse};
use crate::span::Span;
use std::sync::Arc;

/// `f` is abstract, so what mentions it reads its signature alone; `g` unfolds.
fn h(f: &str, g: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub f : N\nf = {f}\n\nabbrev pub g : N\ng = {g}\n"
    )
}
/// `a` reads nothing of `f` or `g`; `on-f` and `on-g` mention them and unfold nothing; `by-g` reads the body of `g`.
const U: &str = "from H use N, z, s, f, g\n\npub a : N\na = s z\n\npub on-f : N\non-f = f\n\npub on-g : N\non-g = g\n\npub by-g : Id N g (s z)\nby-g = refl\n";

/// [`U`] with `n` comments at its end: another text, so that its checked file is passed over and its groups are looked up one by one.
fn u(n: usize) -> String {
    format!("{U}{}", "-- a comment\n".repeat(n))
}

/// Where the runs under the flag keep what they check: in the directory of the others, or in one of their own with that one below it.
struct Dirs {
    room: Room,
    two: bool,
}

impl Dirs {
    fn both(test: &str) -> [Dirs; 2] {
        [false, true].map(|two| Dirs {
            room: Room::new(&format!("lent-{test}-{two}")),
            two,
        })
    }
    fn plain(&self) -> PathBuf {
        self.room.dir("plain")
    }
    fn of_the_flag(&self) -> PathBuf {
        self.room.dir(if self.two { "holes" } else { "plain" })
    }
    /// One run over `H` and `U`, held to a run with no cache; and, under the flag in two folders, to leaving the folder below as it lay.
    fn run(&self, h: &str, u: &str, flag: bool) -> LibraryChecked {
        let texts = [("H", h), ("U", u)];
        let under = move |o: CheckOptions| CheckOptions {
            allow_holes: flag,
            ..o
        };
        let (own, below) = match (flag, self.two) {
            (true, true) => (self.of_the_flag(), vec![all_of(self.plain())]),
            _ => (self.plain(), Vec::new()),
        };
        std::fs::create_dir_all(self.plain()).expect("made");
        let before = holds(&self.plain());
        let c = check_under(&texts, Some(own), below, under);
        if flag && self.two {
            assert!(holds(&self.plain()) == before, "something below has moved");
        }
        let fresh = check_under(&texts, None, Vec::new(), under);
        let verdicts = |c: &LibraryChecked| crate::session::verdicts_among(&c.modules);
        assert_eq!(verdicts(&c), verdicts(&fresh), "two folders: {}", self.two);
        if !loaded(of(&c, "U")) {
            assert_eq!(rows(&c), rows(&fresh), "two folders: {}", self.two);
        }
        c
    }
    fn records_of_u(&self, dir: PathBuf) -> usize {
        let at = Cache { dir, threads: 0 }.records_path_of("U");
        crate::records::Pack::read(&at, "U", "").0.len()
    }
}

/// What a run says of each declaration of `U`.
fn rows(c: &LibraryChecked) -> Vec<String> {
    (of(c, "U").decls.iter())
        .map(|d| {
            let errors: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let helpers: Vec<String> = (d.auxiliary.iter())
                .map(|a| format!("{} : {} = {}", a.name, a.ty, a.body))
                .collect();
            format!(
                "{} {:?} assumed {} on {:?} {errors:?} {helpers:?}",
                d.name, d.status, d.assumed, d.depends_on_holes
            )
        })
        .collect()
}

fn row<'c>(c: &'c LibraryChecked, name: &str) -> &'c crate::session::DeclReport {
    (of(c, "U").decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no row of {name}"))
}

fn installed(c: &LibraryChecked, name: &str) -> bool {
    matches!(row(c, name).record, RecordUse::Installed { .. })
}

/// The first run under the flag installs what a run without it recorded. What a pack below has lent and the run has used is the flag's own from then on, so the run after needs nothing
/// below; in one directory nothing is copied, and the pack does not grow.
#[test]
fn a_run_under_the_flag_installs_what_a_run_without_it_recorded() {
    for d in Dirs::both("taken") {
        let proved = h("z", "s z");
        d.run(&proved, &u(0), false);
        let made = d.records_of_u(d.plain());
        assert!(made >= 4, "PREMISE: {made} records");
        let c = d.run(&proved, &u(1), true);
        for name in ["a", "on-f", "on-g", "by-g"] {
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
        }
        assert_eq!(d.records_of_u(d.of_the_flag()), made, "two: {}", d.two);
        if d.two {
            std::fs::remove_dir_all(d.plain().join("records")).expect("removed");
        }
        let c = d.run(&proved, &u(2), true);
        for name in ["a", "on-f", "on-g", "by-g"] {
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
        }
    }
}

/// What a pack below has lent and the run has not used is not saved.
#[test]
fn a_lent_record_that_was_not_used_is_not_saved() {
    let [_, d] = Dirs::both("unused");
    let proved = h("z", "s z");
    d.run(&proved, &format!("{U}\npub gone : N\ngone = z\n"), false);
    let made = d.records_of_u(d.plain());
    d.run(&proved, U, true);
    assert_eq!(d.records_of_u(d.of_the_flag()), made - 1);
}

/// A HOLE DUG BENEATH A RECORD IS NOT HIDDEN BY IT. A hole in a definition that unfolds leaves its row as it was. What only mentions it is installed, and is told to rest on the hole: that
/// is settled from the kernel's items, and is no part of a record. What read its body has a read that fails, and is elaborated. A hole in an abstract definition moves its row, since the
/// kernel holds another kind of item for it: what mentions it is elaborated, and is told likewise.
#[test]
fn a_hole_that_is_dug_beneath_a_lent_record_is_told_or_unseats_it() {
    let stale = |c: &LibraryChecked, name: &str| {
        let record = &row(c, name).record;
        let why = match record {
            RecordUse::NotInstalled { why, .. } => Some(why),
            _ => None,
        };
        assert!(
            matches!(why, Some(NotUsed::Stale { .. })),
            "{name}: {record:?}"
        );
    };
    for d in Dirs::both("dug-unfolds") {
        d.run(&h("z", "s z"), &u(0), false);
        let c = d.run(&h("z", "?"), &u(1), true);
        assert!(installed(&c, "on-g"), "{:?}", row(&c, "on-g").record);
        assert_eq!(row(&c, "on-g").depends_on_holes, ["H.g"]);
        stale(&c, "by-g");
        assert_ne!(row(&c, "by-g").status, Status::Admitted);
        assert!(installed(&c, "a") && installed(&c, "on-f"));
        assert!(row(&c, "a").depends_on_holes.is_empty());
    }
    for d in Dirs::both("dug-abstract") {
        d.run(&h("z", "s z"), &u(0), false);
        let c = d.run(&h("?", "s z"), &u(1), true);
        stale(&c, "on-f");
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert!(installed(&c, "a") && installed(&c, "on-g") && installed(&c, "by-g"));
    }
}

/// A RECORD THAT A RUN WITHOUT THE FLAG MADE NEVER RESTED ON A HOLE: in such a run what mentions a hole is skipped, and gets no record. So under the flag there is none to install for it.
#[test]
fn a_run_without_the_flag_records_nothing_that_rests_on_a_hole() {
    for d in Dirs::both("never") {
        let holed = h("?", "s z");
        let plain = d.run(&holed, &u(0), false);
        assert_ne!(row(&plain, "on-f").status, Status::Admitted, "PREMISE");
        let c = d.run(&holed, &u(1), true);
        assert!(
            matches!(row(&c, "on-f").record, RecordUse::NotFound { .. }),
            "{:?}",
            row(&c, "on-f").record
        );
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert!(installed(&c, "a"), "{:?}", row(&c, "a").record);
    }
}

/// A RECORD THAT WAS MADE WHILE THE HOLE STOOD comes from a run in which the holed definition, and all that mentions it, was not admitted. A group with no hole can fare otherwise
/// there than under the flag. Each such record is missed by its key or refused by a read. `y` spells a constructor that `D`, which rests on the hole, has too: its key differs.
/// `dropped` mentions the hole where elaboration drops the mention: it was skipped, and has no record. `t`'s note prints a name behind the word `H`, which the hole has for its name: it read
/// that no definition had that name. `free` looks at none of it, and is installed.
#[test]
fn a_record_that_was_made_while_the_hole_stood_is_missed_or_refused_where_the_flag_matters() {
    const TEXT: &str = "pub H : Type 0\nH = ?\n
pub data D : Type 0 where\n  c : H → D\n
pub data E : Type 0 where\n  c : E\n
pub y : E\ny = c\n
abbrev pub K : Type 0 → Type 0 → Type 0\nK X Y = X\n
pub dropped : E → E\ndropped = λ (x : K E H). x\n
pub t : package.H.N\nt = search (package.H.g)\n
pub free : Type 1\nfree = Type 0\n";
    for d in Dirs::both("while") {
        let proved = h("z", "s z");
        let plain = d.run(&proved, TEXT, false);
        for name in ["y", "t", "free"] {
            assert_eq!(
                row(&plain, name).status,
                Status::Admitted,
                "PREMISE: {name}"
            );
        }
        assert_ne!(row(&plain, "dropped").status, Status::Admitted, "PREMISE");
        let c = d.run(&proved, TEXT, true);
        for name in ["y", "dropped"] {
            let record = &row(&c, name).record;
            assert!(
                matches!(record, RecordUse::NotFound { .. }),
                "{name}: {record:?}"
            );
        }
        let record = &row(&c, "t").record;
        assert_eq!(record.word(), "stale-name-taken", "{record:?}");
        assert!(installed(&c, "free"), "{:?}", row(&c, "free").record);
        assert_eq!(row(&c, "dropped").status, Status::Admitted);
    }
}

/// THE OTHER WAY: what a run under the flag records of a group that no hole has touched serves a run without the flag over the same directory. What mentions a hole, by a mention that
/// is dropped too, or rests on one, does not, also once the hole is filled.
#[test]
fn a_run_without_the_flag_installs_what_a_run_under_it_recorded_beside_it() {
    let own = "\npub above : N\nabove = on-g\n\npub mine : N\nmine = ?\n\nabbrev K : Type 0 → N → Type 0\nK X y = X\n\npub dropped : N → N\ndropped = λ (x : K N g). x\n";
    let text =
        |n: usize| format!("{}{own}", u(n)).replace("pub by-g : Id N g (s z)\nby-g = refl\n", "");
    for d in Dirs::both("back") {
        let holed = h("z", "?");
        d.run(&holed, &text(0), true);
        let c = d.run(&holed, &text(1), false);
        assert_eq!(installed(&c, "a") && installed(&c, "on-f"), !d.two);
        for name in ["on-g", "above", "mine", "dropped"] {
            assert!(!installed(&c, name), "{name}");
            assert_ne!(row(&c, name).status, Status::Admitted, "{name}");
        }
        let c = d.run(&h("z", "s z"), &text(2), false);
        for name in ["on-g", "above", "mine", "dropped"] {
            assert!(!installed(&c, name), "{name}");
        }
    }
}

/// Nor does a set of a set whose member is a constructor that rests on a hole.
#[test]
fn a_set_that_reaches_a_hole_through_a_constructor_stays_under_the_flags_key() {
