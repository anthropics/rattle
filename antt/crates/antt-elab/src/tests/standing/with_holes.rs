// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE RECORD UNDER `--allow-holes` (docs/packaging.md §4.3a). A run under the flag goes by a record of what was judged, as a run without it does:
//! - it keeps A RECORD OF ITS OWN, `judged-with-holes`, in the cache's own directory;
//! - it also goes by the lines of THE PLAIN RECORD, in its own directory and in each directory below, each over the file that lies beside it, for a module that is whole and rests on no file in
//!   part: such a line says that nothing which the module reaches has a hole or a refusal, and of such a module a run says the same with the flag and without it;
//! - the other way about, a run without the flag goes by the flag's lines in its own directory, for such a module that reaches no hole;
//! - a root may stand over a checked file that lies in a directory BELOW;
//! - a module that STATES A HOLE OR RESTS ON ONE stands too, its rows kept on its line: the declarations with holes, goals and all, and what each declaration rests on.
//!
//! A hole that goes untold is a wrong yes: a host reads "no row" as "no hole beneath". So every [`World::run_under`] holds a run under the flag with the records to one without them and to one
//! over an empty directory, row by row ([`told_of_holes`], [`told_of_all`]), and most tests here need to state only how each module came. Each is run in both layouts ([`Layout`]).

use super::*;
use Layout::{OneDirectory, TwoFolders};

mod kinds_of_hole;
mod limits_and_roots;
mod lines;
mod refused;
mod two_kinds;
mod walk;

const LAYOUTS: [Layout; 2] = [OneDirectory, TwoFolders];

/// A [`World`] of modules held in memory, for the test `test`, laid out so.
fn world(test: &str, layout: Layout, texts: &[(&str, &str)]) -> World {
    World::memory(&format!("holes-{test}-{layout:?}"), texts).laid_out(layout)
}

fn commented(text: &str) -> String {
    format!("{text}-- a comment\n")
}

/// One run under the flag, held as [`World::run_under`] holds it, told shortly.
fn flagged(w: &World, roots: &[&str]) -> Told {
    told(&w.run_under(roots, allow_holes))
}

fn row<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> Vec<&'c crate::session::DeclReport> {
    let rows = c.module(module).expect("reported").decls.iter();
    rows.filter(|d| d.name == name).collect()
}

// ------------------------------------------------------------------------------------------------ the author's loop

/// WHAT THE USE OF A PLAIN LINE UNDER THE FLAG LEANS ON: of a module beneath which nothing has a hole, the two kinds of run write THE SAME CHECKED FILE, byte for byte. Each kind makes the same
/// modules from nothing, in a world of its own: a data type, a definition that reads a body, an axiom and a user of it. (Were the files other, then over one directory a plain line's length
/// would speak of a file that a run under the flag has replaced, and a host that gathers the files would carry out another file than the run without the flag left.)
#[test]
fn of_modules_with_no_hole_beneath_them_both_kinds_of_run_write_the_same_files() {
    let texts = [
        (
            "H",
            &*H.replace("pub f : N\nf = ?", "abbrev pub f : N\nf = suc zero"),
        ),
        ("U", U),
        ("W", W),
        (
            "A",
            "from H use N\n\naxiom pub given : N\n\npub a : N\na = given\n",
        ),
        (
            "R",
            "from H use N, suc, zero, f\n\npub r : Id N f (suc zero)\nr = refl\n",
        ),
    ];
    let roots = ["H", "U", "W", "A", "R"];
    let files = |test: &str, under: Under| -> Vec<Vec<u8>> {
        let w = world(test, OneDirectory, &texts);
        let said = told(&w.run_under(&roots, under));
        assert!(said.iter().all(|(_, how)| *how == Made), "{test}: {said:?}");
        let cache = w.cache(WITH);
        (roots.iter())
            .map(|name| std::fs::read(cache.path_of(name)).expect("it has a checked file"))
            .collect()
    };
    let (plain, flagged) = (
        files("bytes-plain", plainly),
        files("bytes-flag", allow_holes),
    );
    for ((name, plain), flagged) in roots.iter().zip(&plain).zip(&flagged) {
        assert!(
            plain == flagged,
            "{name}: the two kinds of run write other files"
        );
    }
}

/// A hole, and a definition beside it that rests on nothing.
const H: &str = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub good : N\ngood = zero\n\npub f : N\nf = ?\n";
/// It rests on the hole.
const U: &str = "from H use N, f\n\npub x : N\nx = f\n";
/// It imports the module with the hole, and rests on no hole.
const W: &str = "from H use N, good\n\npub w : N\nw = good\n";
/// A hole whose signature rests on the hole of `H`.
const HOLED_ABOVE: &str = "from H use N, f\n\npub g : Id N f f\ng = ?\n";
const THREE: [&str; 3] = ["H", "U", "W"];

/// THE TEST THAT FINDS A HOLE LOST. `H.f` is a hole, `U.x` mentions it, and `W` mentions only `H.good`. An edit, and then three runs under the flag: each says what a run with no cache
/// says, which [`World::run_under`] sees to, and from the second on all three modules stand. (As the design first stood, whether a module rests on a hole was read at a place that a module
/// made from source does not pass: the second run said that there was no hole.)
#[test]
fn after_an_edit_each_run_under_the_flag_tells_of_the_hole_and_from_the_second_on_all_stand() {
    for layout in LAYOUTS {
        let mut w = world("lost", layout, &[("H", H), ("U", U), ("W", W)]);
        assert_eq!(flagged(&w, &THREE), all(&THREE, Made), "{layout:?}");
        for edited in [commented(H), H.to_string()] {
            w.set("H", &edited);
            for run in 1..=3 {
                let c = w.run_under(&THREE, allow_holes);
                let assumed: Vec<String> = (crate::session::assumed_of(&c.modules).iter())
                    .map(|listed| listed.whole_name())
                    .collect();
                assert_eq!(assumed, ["H.f"], "{layout:?}, run {run}");
                let x = &c.module("U").expect("reported").decls;
                assert!(
                    matches!(&x[..], [x] if x.name == "x" && x.depends_on_holes == ["H.f"]),
                    "{layout:?}, run {run}: {x:?}"
                );
                assert!(c.module("W").expect("reported").decls.is_empty() || run == 1);
                assert_eq!(
                    Verdict::of_file(&[], None, &c.modules),
                    Verdict::AcceptedWithHoles,
                    "{layout:?}, run {run}"
                );
                if run > 1 {
                    assert_eq!(told(&c), all(&THREE, Stands), "{layout:?}, run {run}");
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ which record a root stands by

/// A module above an edit that rests on a hole, or has one, is left unopened while the same holes lie under what it needs. What then opens it finds the hole under a sealed body.
#[test]
fn what_rests_on_the_same_holes_as_before_is_not_loaded_for_its_rows() {
    let top = "from U use x\nfrom H use N\n\npub t : N\nt = x\n";
    let roots = ["H", "U", "G", "T"];
    for layout in LAYOUTS {
        let texts = [("H", H), ("U", U), ("G", HOLED_ABOVE), ("T", top)];
        let mut w = world("as-said", layout, &texts);
        flagged(&w, &roots);
        let mut above = |module: &str, text: &str| {
            w.set(module, text);
            let c = w.run_under(&roots, allow_holes);
            let under = |d: &&crate::session::DeclReport| d.depends_on_holes.join(" ");
            let t: Vec<String> = row(&c, "T", "t").iter().map(under).collect();
            (["U", "G", "T"].map(|name| of(&told(&c), name)), t.concat())
        };
        let more = format!("{H}\npub other : N\nother = ?\n");
        assert_eq!(above("H", &more), ([Unopened; 3], "H.f".into()));
        let edited = above("T", &commented(top));
        assert_eq!(edited, ([Loaded, Stands, Made], "H.f".into()));
        let moved = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub other : N\nother = ?\n\npub f : N\nf = other\n";
        let (came, under) = above("H", moved);
        assert_eq!((came[2], &*under), (Loaded, "H.other"));
        let filled = moved.replace("other = ?", "other = zero");
        assert_eq!(above("H", &filled).1, "");
        let (came, under) = above("H", moved);
        assert_eq!((came[2], &*under), (Loaded, "H.other"));
    }
}

/// The same through a type: `T` names a data type alone, whose constructor names a definition that turns from resting on nothing to resting on the hole, and back.
#[test]
fn a_hole_that_comes_under_a_type_reaches_what_names_the_type_alone() {
    let v = |is: &str| format!("from H use N, f, good\n\npub v : N\nv = {is}\n");
    let data = "from H use N\nfrom V use v\n\npub data D : Type 0 where\n  d : Id N v v → D\n";
    let top = "from Y use D\nfrom H use N, f\n\npub t : D → D\nt x = x\n\npub u : N\nu = f\n";
    let roots = ["H", "V", "Y", "T"];
    let texts = [("H", H), ("V", &*v("good")), ("Y", data), ("T", top)];
    let mut w = world("under-a-type", OneDirectory, &texts);
    for (is, rows) in [("good", 1), ("f", 1), ("good", 0), ("f", 1)] {
        w.set("V", &v(is));
        let c = w.run_under(&roots, allow_holes);
        let t = row(&c, "T", "t");
        let rests = t.iter().any(|d| d.depends_on_holes == ["H.f"]);
        assert_eq!((t.len(), rests), (rows, is == "f"), "{is}");
    }
}

/// What stands with no body, by the reports of `c`, by whole names.
fn assumed(c: &LibraryChecked) -> Vec<String> {
