// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a line of the flag's record keeps, and the order of the reports of roots that stand.

use super::*;

// ------------------------------------------------------------------------------------------------ what a line keeps

/// An axiom, and an axiom whose type rests on the hole.
const AXIOMS: &str = "from H use N, f\n\naxiom pub ax : N\n\naxiom pub over : Id N f f\n";
/// `both` rests on the hole and on an axiom; `on-ax` on the axiom alone; `clean` on neither.
const RESTS_ON_BOTH: &str = "from H use N, f, good\nfrom Ax use ax\n\npub pick : N → N → N\npick a b = a\n\npub both : N\nboth = pick f ax\n\npub on-ax : N\non-ax = ax\n\npub clean : N\nclean = good\n";

/// THE TWO STRINGS ARE MERGED BY NAME AND PLACE. A declaration with a hole can itself rest on another hole, and so can an axiom. Such a one is on its file's `holes` line, or its `axioms` line,
/// which hold nothing of what it rests on, and also among the rows that rest. Where its module stands it has ONE row, with its status, its goals, and the hole beneath it. And a row that
/// rests on a hole and on an axiom keeps both lists.
#[test]
fn a_standing_row_has_its_goals_and_what_it_rests_on_holes_and_axioms() {
    let texts = [
        ("H", H),
        ("G", HOLED_ABOVE),
        ("Ax", AXIOMS),
        ("R", RESTS_ON_BOTH),
    ];
    let roots = ["H", "G", "Ax", "R"];
    for layout in LAYOUTS {
        let w = world("merge", layout, &texts);
        for run in 1..=4 {
            let at = format!("{layout:?}, run {run}");
            let c = w.run_under(&roots, allow_holes);
            if run > 1 {
                assert_eq!(told(&c), all(&roots, Stands), "{at}");
            }
            let [g] = row(&c, "G", "g")[..] else {
                panic!("{at}: one row of `g`: {:?}", row(&c, "G", "g"))
            };
            assert_eq!(
                (g.status, g.assumed, g.goals.len()),
                (Status::HasHoles, true, 1),
                "{at}"
            );
            assert_eq!(g.depends_on_holes, ["H.f"], "{at}");
            let [over] = row(&c, "Ax", "over")[..] else {
                panic!("{at}: one row of `over`: {:?}", row(&c, "Ax", "over"))
            };
            assert_eq!((over.status, over.assumed), (Status::Axiom, true), "{at}");
            assert_eq!(over.depends_on_holes, ["H.f"], "{at}");
            let [ax] = row(&c, "Ax", "ax")[..] else {
                panic!("{at}: one row of `ax`")
            };
            assert!(ax.depends_on_holes.is_empty(), "{at}");
            let [both] = row(&c, "R", "both")[..] else {
                panic!("{at}: one row of `both`")
            };
            assert_eq!(
                (
                    both.status,
                    &both.depends_on_holes[..],
                    &both.depends_on_axioms[..]
                ),
                (
                    Status::Admitted,
                    &["H.f".to_string()][..],
                    &["Ax.ax".to_string()][..]
                ),
                "{at}"
            );
            assert_eq!(assumed(&c), ["H.f", "G.g", "Ax.ax", "Ax.over"], "{at}");
            assert_eq!(axioms(&c), ["Ax.ax", "Ax.over"], "{at}");
        }
    }
}

/// THE FLAG'S RECORD IS A FUNCTION OF WHAT WAS CHECKED, like every other file of the cache: whichever road made a line, it says the same. Here the lines are made by a run that elaborates the modules;
/// by a run that finds their files and no record, and loads them for their holes; in several runs; and with the roots in another order. (A run that elaborates a module has a row for each of its
/// declarations, and one that loads it only for those under which a hole stands: a line keeps what both have.)
#[test]
fn the_bytes_of_the_flags_record_are_a_function_of_what_was_checked() {
    let texts = [
        ("H", H),
        ("G", HOLED_ABOVE),
        ("Ax", AXIOMS),
        ("R", RESTS_ON_BOTH),
    ];
    let every: &[&str] = &["H", "G", "Ax", "R"];
    for layout in LAYOUTS {
        let record = |test: &str, forgets: bool, runs: &[&[&str]]| {
            let w = world(test, layout, &texts);
            for roots in runs {
                if forgets {
                    let _ = std::fs::remove_file(w.record_of_the_flag());
                }
                w.with_the_record(roots, allow_holes);
            }
            std::fs::read(w.record_of_the_flag()).expect("the record")
        };
        let first = record("bytes-1", false, &[every]);
        assert!(
            record("bytes-2", false, &[every, every, every]) == first,
            "{layout:?}: runs in which all stand"
        );
        assert!(
            record("bytes-3", true, &[every, every]) == first,
            "{layout:?}: made by a run that loads the modules"
        );
        assert!(
            record("bytes-4", false, &[&["R", "Ax", "G", "H"]]) == first,
            "{layout:?}: another order of the roots"
        );
        assert!(
            record("bytes-5", false, &[&["H"], &["Ax"], &["R", "G"]]) == first,
            "{layout:?}: in several runs"
        );
    }
}

/// What a line keeps of what the declarations rest on is read back as it was written; and a string that is not in this build's form, or whose places are no places of the module's text, is
/// refused, so that its root is visited.
#[test]
fn what_the_declarations_rest_on_is_read_back_as_it_was_written() {
    use crate::incr::reuse::{decode_resting, encode_resting};
    let texts = [("H", H), ("Ax", AXIOMS), ("R", RESTS_ON_BOTH)];
    let w = world("resting", OneDirectory, &texts);
    let c = w.run_under(&["H", "Ax", "R"], allow_holes);
    let r = c.module("R").expect("reported");
    let line = encode_resting(&r.decls);
    let back = decode_resting(&line, &r.src, 0).expect("it is read");
    let [both] = &back[..] else {
        panic!("one row rests on a hole: {back:?}")
    };
    let [row] = row(&c, "R", "both")[..] else {
        panic!("one row")
    };
    assert_eq!(
        (&both.name, both.kind, both.span),
        (&row.name, row.kind, row.span)
    );
    assert_eq!(
        (&both.on_holes, &both.on_axioms),
        (&row.depends_on_holes, &row.depends_on_axioms)
    );
    assert_eq!(
        (&both.on_holes[..], &both.on_axioms[..]),
        (&["H.f".to_string()][..], &["Ax.ax".to_string()][..])
    );
    // (nothing rests: an empty string, and not a list)
    assert_eq!(
        encode_resting(&c.module("H").expect("reported").decls[..1]),
        ""
    );
    assert_eq!(decode_resting("", &r.src, 0), Some(Vec::new()));
    for (what, bad) in [
        ("no list", "{}".to_string()),
        ("a row that is no list", "[1]".to_string()),
        ("a row that is short", r#"[["both"]]"#.to_string()),
        (
            "a kind that there is none of",
            line.replace("definition", "nothing"),
