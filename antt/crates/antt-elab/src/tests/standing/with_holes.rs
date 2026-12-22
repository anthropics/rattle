
























                    "{at}: {name}"
                    "{layout:?}, run {run}"
                    "{layout:?}, run {run}: {x:?}"
                    .collect();
                    .map(|listed| listed.whole_name())
                    assert_eq!(told(&c), all(&THREE, Stands), "{layout:?}, run {run}");
                    has_a_line(&own, crate::judged::Of::WithHoles, name),
                    matches!(&x[..], [x] if x.name == "x" && x.depends_on_holes == ["H.f"]),
                    Verdict::AcceptedWithHoles,
                    Verdict::of_file(&[], None, &c.modules),
                );
                );
                );
                assert!(
                assert!(
                assert!(!c.module(name).expect("reported").file_written, "{name}");
                assert!(c.module("W").expect("reported").decls.is_empty() || run == 1);
                assert!(lies_in(&c, name, &w.cache(WITH)), "{at}: {name}");
                assert!(lies_in(&c, name, &w.cache(WITH)), "{layout:?}: {name}");
                assert!(lies_in(&c, name, &w.cache_of_the_flag(WITH)), "{name}");
                assert_eq!(
                assert_eq!(assumed, ["H.f"], "{layout:?}, run {run}");
                if run > 1 {
                let assumed: Vec<String> = (crate::session::assumed_of(&c.modules).iter())
                let c = w.run_under(&THREE, allow_holes);
                let own = w.cache_of_the_flag(WITH);
                let x = &c.module("U").expect("reported").decls;
                }
            "A",
            "from H use N, suc, zero, f\n\npub r : Id N f (suc zero)\nr = refl\n",
            "from H use N\n\naxiom pub given : N\n\npub a : N\na = given\n",
            "H",
            "PREMISE"
            "PREMISE: {plain:?}"
            "R",
            "{name}: the two kinds of run write other files"
            &*H.replace("pub f : N\nf = ?", "abbrev pub f : N\nf = suc zero"),
            (["U", "G", "T"].map(|name| of(&told(&c), name)), t.concat())
            (of(&plain, "U"), of(&plain, "W"), of(&plain, "D")),
            (StandsInPart, Stands, Stands),
            .collect()
            .map(|name| std::fs::read(cache.path_of(name)).expect("it has a checked file"))
            assert!(!cache.judged_path().exists(), "{layout:?}: a plain record");
            assert!(!stands(of(&first, name)), "{layout:?}: {first:?}");
            assert!(files(&w.cache_of_the_flag(WITH).dir).is_empty());
            assert!(super::super::below::holds(&w.cache(WITH).dir) == before);
            assert_eq!(told(&c), all(&FOUR, Stands), "{at}");
            assert_eq!(told(&c), all(&FOUR, Stands), "{layout:?}, run {run}");
            assert_eq!(told(&c), all(&FOUR, Stands), "{layout:?}, run {run}");
            assert_eq!(verdict(&c), Verdict::Accepted, "{layout:?}, run {run}");
            folder_is_there,
            for name in FOUR {
            for name in FOUR {
            for name in FOUR {
            for run in 1..=3 {
            let at = format!("the folder is there: {folder_is_there}, run {run}");
            let c = w.run_under(&FOUR, allow_holes);
            let c = w.run_under(&FOUR, allow_holes);
            let c = w.run_under(&FOUR, allow_holes);
            let c = w.run_under(&roots, allow_holes);
            let t: Vec<String> = row(&c, "T", "t").iter().map(under).collect();
            let under = |d: &&crate::session::DeclReport| d.depends_on_holes.join(" ");
            plain == flagged,
            std::fs::create_dir_all(w.cache_of_the_flag(road).dir).expect("made");
            std::fs::read(&at).expect("its file"),
            std::fs::write(place, [&bytes[..], b"\n"].concat()).expect("written");
            w.cache(WITHOUT).path_of("D"),
            w.cache_of_the_flag(WITH).dir.exists(),
            w.set("H", &edited);
            w.set(module, text);
            }
            }
            }
            }
        "loop",
        "the plain lines have not worn out"
        "{first:?}"
        &[("H", &filled), ("U", U), ("W", W), ("D", D)],
        (
        (
        (
        ("U", U),
        ("W", W),
        (Made, Stands),
        (of(&first, "H"), of(&first, "D")),
        (roots.iter())
        ),
        ),
        ),
        );
        );
        );
        );
        .collect()
        .map(|listed| listed.whole_name())
        // A file below that has another length: its root is visited.
        all(&roots, Stands),
        assert!(
        assert!(!stands(of(&flagged(&w, &FOUR), "D")));
        assert!(files(&w.cache_of_the_flag(WITH).dir).is_empty());
        assert!(first.iter().all(|(_, how)| kept(*how)), "{first:?}");
        assert!(lies_in(&c, "H", &w.cache_of_the_flag(WITH)), "run {run}");
        assert!(said.iter().all(|(_, how)| *how == Made), "{test}: {said:?}");
        assert!(w.record_of_the_flag().is_file(), "{layout:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!((came[2], &*under), (Loaded, "H.other"));
        assert_eq!((came[2], &*under), (Loaded, "H.other"));
        assert_eq!((t.len(), rests), (rows, is == "f"), "{is}");
        assert_eq!(above("H", &filled).1, "");
        assert_eq!(above("H", &more), ([Unopened; 3], "H.f".into()));
        assert_eq!(assumed(&c), ["H.f"], "run {run}");
        assert_eq!(assumed(&c), ["H.f"], "{layout:?}");
        assert_eq!(edited, ([Loaded, Stands, Made], "H.f".into()));
        assert_eq!(flagged(&w, &FOUR), all(&FOUR, Made), "{layout:?}");
        assert_eq!(flagged(&w, &roots), all(&roots, Stands), "{layout:?}");
        assert_eq!(flagged(&w, &THREE), all(&THREE, Made), "{layout:?}");
        assert_eq!(of(&first, "D"), Stands, "{layout:?}");
        assert_eq!(told(&c), all(&roots, Stands), "run {run}");
        assert_eq!(w.run(&FOUR), all(&FOUR, Stands), "{layout:?}");
        files("bytes-flag", allow_holes),
        files("bytes-plain", plainly),
        flagged(&w, &roots);
        for cache in [w.cache(WITH), w.cache_of_the_flag(WITH)] {
        for edited in [commented(H), H.to_string()] {
        for name in THREE {
        for place in [&at, &twin] {
        for road in [WITH, WITHOUT].into_iter().filter(|_| folder_is_there) {
        for run in 1..=2 {
        for run in 2..=3 {
        for run in 2..=4 {
        if layout == TwoFolders {
        let (bytes, twin) = (
        let (came, under) = above("H", moved);
        let (came, under) = above("H", moved);
        let at = w.cache(WITH).path_of("D");
        let before = super::super::below::holds(&w.cache(WITH).dir);
        let c = w.run_under(&roots, allow_holes);
        let c = w.run_under(&roots, allow_holes);
        let c = w.run_under(&roots, allow_holes);
        let cache = w.cache(WITH);
        let edited = above("T", &commented(top));
        let filled = moved.replace("other = ?", "other = zero");
        let first = flagged(&w, &FOUR);
        let first = told(&c);
        let more = format!("{H}\npub other : N\nother = ?\n");
        let moved = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub other : N\nother = ?\n\npub f : N\nf = other\n";
        let mut above = |module: &str, text: &str| {
        let mut w = world("as-said", layout, &texts);
        let mut w = world("lost", layout, &[("H", H), ("U", U), ("W", W)]);
        let plain = w.run(&roots);
        let rests = t.iter().any(|d| d.depends_on_holes == ["H.f"]);
        let roots = ["H", "U", "W", "D"];
        let said = told(&w.run_under(&roots, under));
        let t = row(&c, "T", "t");
        let texts = [("H", H), ("U", U), ("G", HOLED_ABOVE), ("T", top)];
        let w = world("lent", layout, &FOUR_TEXTS);
        let w = world("over", layout, &[("H", H), ("U", U), ("W", W), ("D", D)]);
        let w = world("road", layout, &FOUR_TEXTS);
        let w = world(&format!("below-{folder_is_there}"), TwoFolders, &FOUR_TEXTS);
        let w = world(test, OneDirectory, &texts);
        std::fs::remove_file(w.record()).expect("the plain record");
        TwoFolders,
        w.run(&roots),
        w.run(&roots);
        w.set("V", &v(is));
        w.settle(&FOUR);
        w.settle(&FOUR);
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
    (crate::session::assumed_of(&c.modules).iter())
    );
    );
    );
    );
    // (The flag's own folder is there already; or nothing has made it yet, and the run, which has no file to put there, makes it for its record.)
    ];
    assert!(lies_in(&c, "D", &w.cache(WITH)));
    assert_eq!(
    assert_eq!(
    assert_eq!(assumed(&c), [""; 0]);
    assert_eq!(flagged(&w, &roots), all(&roots, Stands));
    assert_eq!(flagged(&w, &roots), all(&roots, Stands));
    assert_eq!(of(&told(&c), "D"), Stands);
    at.is_some_and(|at| at.is_file() && at.starts_with(&cache.dir))
    for ((name, plain), flagged) in roots.iter().zip(&plain).zip(&flagged) {
    for (is, rows) in [("good", 1), ("f", 1), ("good", 0), ("f", 1)] {
    for folder_is_there in [true, false] {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for run in 2..=4 {
    format!("{text}-- a comment\n")
    let (plain, flagged) = (
    let at = c.module(name).expect("reported").checked_file_at.as_ref();
    let c = w.run_under(&roots, allow_holes);
    let c = w.run_under(&roots, allow_holes);
    let data = "from H use N\nfrom V use v\n\npub data D : Type 0 where\n  d : Id N v v → D\n";
    let files = |test: &str, under: Under| -> Vec<Vec<u8>> {
    let filled = H.replace("f = ?", "f = zero");
    let first = told(&c);
    let mut w = world(
    let mut w = world("under-a-type", OneDirectory, &texts);
    let record = crate::judged::Record::read_of(&cache.dir, of);
    let roots = ["H", "U", "G", "T"];
    let roots = ["H", "U", "W", "A", "R"];
    let roots = ["H", "U", "W", "D"];
    let roots = ["H", "V", "Y", "T"];
    let rows = c.module(module).expect("reported").decls.iter();
    let texts = [
    let texts = [("H", H), ("V", &*v("good")), ("Y", data), ("T", top)];
    let top = "from U use x\nfrom H use N\n\npub t : N\nt = x\n";
    let top = "from Y use D\nfrom H use N, f\n\npub t : D → D\nt x = x\n\npub u : N\nu = f\n";
    let v = |is: &str| format!("from H use N, f, good\n\npub v : N\nv = {is}\n");
    record.number(name).is_some_and(|k| record.has_a_line(k))
    rows.filter(|d| d.name == name).collect()
    told(&w.run_under(roots, allow_holes))
    Verdict::of_file(&[], None, &c.modules)
    w.set("H", &filled);
    w.set("H", H);
    w.settle(&roots);
    World::memory(&format!("holes-{test}-{layout:?}"), texts).laid_out(layout)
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// ------------------------------------------------------------------------------------------------ the author's loop
// ------------------------------------------------------------------------------------------------ which record a root stands by
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!   part: such a line says that nothing which the module reaches has a hole or a refusal, and of such a module a run says the same with the flag and without it;
//! - a module that STATES A HOLE OR RESTS ON ONE stands too, its rows kept on its line: the declarations with holes, goals and all, and what each declaration rests on.
//! - a root may stand over a checked file that lies in a directory BELOW;
//! - it also goes by the lines of THE PLAIN RECORD, in its own directory and in each directory below, each over the file that lies beside it, for a module that is whole and rests on no file in
//! - it keeps A RECORD OF ITS OWN, `judged-with-holes`, in the cache's own directory;
//! - the other way about, a run without the flag goes by the flag's lines in its own directory, for such a module that reaches no hole;
//! A hole that goes untold is a wrong yes: a host reads "no row" as "no hole beneath". So every [`World::run_under`] holds a run under the flag with the records to one without them and to one
//! over an empty directory, row by row ([`told_of_holes`], [`told_of_all`]), and most tests here need to state only how each module came. Each is run in both layouts ([`Layout`]).
//! THE RECORD UNDER `--allow-holes` (docs/packaging.md §4.3a). A run under the flag goes by a record of what was judged, as a run without it does:
/// A [`World`] of modules held in memory, for the test `test`, laid out so.
/// A hole whose signature rests on the hole of `H`.
/// A hole, and a definition beside it that rests on nothing.
/// A module above an edit that rests on a hole, or has one, is left unopened while the same holes lie under what it needs. What then opens it finds the hole under a sealed body.
/// A plain line counts under the flag only if NOTHING THAT ITS MODULE REACHES WAS LEFT UNADMITTED. On the road without the flag a hole is a refusal: its module has a file in part, what rests on
/// A ROOT STANDS OVER A FILE THAT LIES BELOW, by a line of the flag's own record. The plain folder has the files and has lost its record, as where a host does not carry that. The first run
/// beside it alone; the others stand at once. And the plain lines have not worn out: a run without the flag finds all standing.
/// cache's own directory or in the directory below, and over the files that the plain runs left, where they lie. It writes nothing: no file, and not the plain record. The plain runs that
/// design first stood, the length of a line's file was asked in the cache's own directory alone: no such line could ever have let a root stand, and a loop that stays under the flag
/// first run under it all three are visited, and the hole is told. A module beside them stands at once.
/// follow find all as they left it.
/// It imports the module with the hole, and rests on no hole.
/// it is skipped, and what reads the rest of the module has a whole file over a file in part, and stands so in every plain run. None of those lines lets a root stand under the flag: in the
/// It rests on the hole.
/// made from source does not pass: the second run said that there was no hole.)
/// modules from nothing, in a world of its own: a data type, a definition that reads a body, an axiom and a user of it. (Were the files other, then over one directory a plain line's length
/// One run under the flag, held as [`World::run_under`] holds it, told shortly.
/// says, which [`World::run_under`] sees to, and from the second on all three modules stand. (As the design first stood, whether a module rests on a hole was read at a place that a module
/// THE AUTHOR'S LOOP IN TWO FOLDERS. After a plain run in which all was admitted the author digs a hole, and runs under the flag again and again. The first such run makes the module
/// THE PLAIN RECORD'S LINES ARE GOOD UNDER THE FLAG. After runs without the flag in which all was admitted, the very first run under it has every root standing: by the plain lines, in the
/// THE ROAD FROM NOTHING under the flag, with no hole anywhere: the first run makes every module, and from the second on every root stands, by the record that such runs keep for
/// The same through a type: `T` names a data type alone, whose constructor names a definition that turns from resting on nothing to resting on the hole, and back.
/// THE TEST THAT FINDS A HOLE LOST. `H.f` is a hole, `U.x` mentions it, and `W` mentions only `H.good`. An edit, and then three runs under the flag: each says what a run with no cache
/// The verdict over all the modules of `c`.
/// themselves. They make no plain record: a run under the flag adds nothing to that.
/// under the flag visits every module, takes each from below, where it lies, and copies nothing up. From the second on all stand, and each report says that its file lies below. (As the
/// What stands with no body, by the reports of `c`, by whole names.
/// WHAT THE USE OF A PLAIN LINE UNDER THE FLAG LEANS ON: of a module beneath which nothing has a hole, the two kinds of run write THE SAME CHECKED FILE, byte for byte. Each kind makes the same
/// Whether the checked file of the module `name`, by its report in `c`, lies in the directory of `cache`; and a file does lie where the report says.
/// Whether the record `of` in the directory of `cache` has a line for the module `name`.
/// which [`World::run_under`] sees to. The hole is filled again as it was: the modules of which the flag's folder has come to hold a file are visited once more, since a plain line speaks of the file
/// with the hole, in the flag's own folder. What stands above it is visited once. From the second run on all stand, wherever their files lie; nothing in the plain folder ever moves,
/// would have gained nothing in this layout.)
/// would speak of a file that a run under the flag has replaced, and a host that gathers the files would carry out another file than the run without the flag left.)
const FOUR_TEXTS: [(&str, &str); 4] = [("A", A), ("B", B), ("C", C), ("D", D)];
const H: &str = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub good : N\ngood = zero\n\npub f : N\nf = ?\n";
const HOLED_ABOVE: &str = "from H use N, f\n\npub g : Id N f f\ng = ?\n";
const LAYOUTS: [Layout; 2] = [OneDirectory, TwoFolders];
const THREE: [&str; 3] = ["H", "U", "W"];
const U: &str = "from H use N, f\n\npub x : N\nx = f\n";
const W: &str = "from H use N, good\n\npub w : N\nw = good\n";
fn a_hole_that_comes_under_a_type_reaches_what_names_the_type_alone() {
fn a_plain_line_over_a_hole_lets_nothing_stand_under_the_flag() {
fn after_an_edit_each_run_under_the_flag_tells_of_the_hole_and_from_the_second_on_all_stand() {
fn assumed(c: &LibraryChecked) -> Vec<String> {
fn commented(text: &str) -> String {
fn flagged(w: &World, roots: &[&str]) -> Told {
fn from_nothing_every_root_stands_from_the_second_run_on_by_a_record_of_its_own() {
fn has_a_line(cache: &Cache, of: crate::judged::Of, name: &str) -> bool {
fn in_two_folders_a_root_stands_over_a_file_that_lies_below() {
fn in_two_folders_the_loop_under_the_flag_visits_what_is_above_an_edit_once() {
fn lies_in(c: &LibraryChecked, name: &str, cache: &Cache) -> bool {
fn of_modules_with_no_hole_beneath_them_both_kinds_of_run_write_the_same_files() {
fn row<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> Vec<&'c crate::session::DeclReport> {
fn the_first_run_under_the_flag_goes_by_the_lines_of_the_runs_without_it() {
fn verdict(c: &LibraryChecked) -> Verdict {
fn what_rests_on_the_same_holes_as_before_is_not_loaded_for_its_rows() {
fn world(test: &str, layout: Layout, texts: &[(&str, &str)]) -> World {
mod kinds_of_hole;
mod limits_and_roots;
mod lines;
mod refused;
mod two_kinds;
mod walk;
use Layout::{OneDirectory, TwoFolders};
use super::*;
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
}
}
}
}
}
}
