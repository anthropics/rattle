// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Down from a module that another passes on: a child behind a row, by whatever else the file names.

use super::*;

/// A module that is passed on is walked like the module itself: from `PP`, after `pub use lib.p as PP`, a path goes down to `lib.p`'s child by its `mod` line, and
/// the child is fetched for it. Whether the path is admitted does not hang on what else the file names. So it is in a term, on an `unfolding` line, in a
/// pattern and for the record of an `open`; from nothing, filling a cache and over it.
#[test]
fn a_path_goes_down_from_a_module_that_is_passed_on_whatever_else_the_file_names() {
    const CHILD: &str = "unfoldable pub x : Type 1\nx = Type 0\n\npub data Two : Type 0 where\n  ff tt : Two\n\n\
                         pub record Pair : Type 1 where\n  pub fst : Type 0\n";
    let mut refused = Vec::new();
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
        let text = format!(
            "{header}abbrev pub t : Type 1\nt = {pp}.B.x\n\n\
             pub u : Type 1\nunfolding {pp}.B.x\nu = Type 0\n\n\
             pub flip : {pp}.B.Two → {pp}.B.Two\nflip {pp}.B.ff = {pp}.B.tt\nflip {pp}.B.tt = {pp}.B.ff\n\n\
             mod _ (r : {pp}.B.Pair) where\n  open r use fst\n\n  pub first : Type 0\n  first = fst\n"
        );
        for (k, reader) in beside_other_mentions(&text, "x").iter().enumerate() {
            let tree = passed_on_with_a_child(&format!("below-a-row-{n}-{k}"), CHILD, reader);
            for cache in [false, true, true] {
                refused.extend(
                    (refused_in(&tree, &["R"], cache).into_iter()).map(|r| (pp, k, cache, r)),
                );
            }
            let (_, modules) = roots_checked(&tree, &["R"], true);
            let taken = ["lib.R", "lib.m", "lib.p", "lib.p.B"].map(|m| (m.to_string(), true));
            assert_eq!(
                modules, taken,
                "{pp} {k}: each is taken from its checked file"
            );
            // (as the file that is checked by name, whose text is read at the end of the order)
            let file = check_file(&tree, "src/R.antt");
            assert!(file.accepted(), "{pp} {k}: {:?}", file.stopped);
        }
    }
    assert_eq!(refused, []);
}

/// What the checked file of a reader states of such a path: the name as it is written; or, if it begins at a qualifier that came through a row, with the line's path in the
/// qualifier's place, behind `package`. A later run asks the loader where that leads, and so has the child at load.
#[test]
fn a_checked_file_states_what_a_path_stands_for_behind_a_row() {
    let lines = |tag: &str, reader: &str| {
        let tree = passed_on_with_a_child(tag, X, reader);
        assert_eq!(refused_in(&tree, &["R"], true), [], "{reader}");
        header_lines(&tree, "lib.R", &["paths", "imports-written"])
    };
    assert_eq!(
        lines(
            "stated-q",
            "use lib.m.PP as Q2\n\nabbrev pub t : Type 1\nt = Q2.B.x\n"
        ),
        [
            "imports-written lib.m lib.m.PP.B..lib.p.B",
            "paths lib.m.PP.B.x 46 52 p"
        ]
    );
    assert_eq!(
        lines("stated-whole", "abbrev pub t : Type 1\nt = lib.m.PP.B.x\n"),
        [
            "imports-written lib.m lib.m.PP.B..lib.p.B",
            "paths lib.m.PP.B.x 26 38 w"
        ]
    );
    // (from a qualifier whose line names its module by `mod` lines the tree can follow the name as it is written)
    assert_eq!(
        lines(
            "stated-plain",
            "use lib.p as Q\n\nabbrev pub t : Type 1\nt = Q.B.x\n"
        ),
        ["imports-written lib.p lib.p.B", "paths Q.B.x 42 47 w"]
    );
    assert_eq!(
        lines(
            "stated-beside",
            "abbrev pub t : Type 1\nt = lib.m.PP.B.x\n\nabbrev pub u : Type 1\nu = lib.p.B.x\n"
        ),
        [
            "imports-written lib.m lib.m.PP.B..lib.p.B lib.p.B",
            "paths lib.m.PP.B.x 26 38 w lib.p.B.x 66 75 w"
        ]
    );
}

/// What a name stands for behind a row begins at the libraries, whatever the file's own header brings under the library's name.
#[test]
fn what_a_path_stands_for_behind_a_row_begins_at_the_libraries() {
    let reader = "use lib.m as lib\n\nabbrev pub t : Type 1\nt = lib.PP.B.x\n";
    let tree = passed_on_with_a_child("below-a-row-covered", X, reader);
    for cache in [false, true, true] {
        assert_eq!(refused_in(&tree, &["R"], cache), [], "cache: {cache}");
    }
}

/// A path may go through one row after another, with a child behind each. The walk needs the table of each child, so each is fetched, and not the last alone.
#[test]
fn a_path_goes_down_behind_each_of_several_rows() {
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
        let reader = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.RR.D.SS.E.x\n");
        let tree = Tree::new(
            &format!("rows-in-a-chain-{n}"),
            &[
                LIB,
                ("src/m.antt", "pub use lib.p as PP\n"),
                ("src/p.antt", "pub mod B\n"),
                ("src/p/B.antt", "pub use lib.q as RR\n"),
                ("src/q.antt", "pub mod D\n"),
                ("src/q/D.antt", "pub use lib.r as SS\n"),
                ("src/r.antt", "pub mod E\n"),
                ("src/r/E.antt", X),
                ("src/R.antt", &reader),
            ],
        );
        for cache in [false, true, true] {
            assert_eq!(refused_in(&tree, &["R"], cache), [], "{pp}, cache: {cache}");
        }
        assert_eq!(
            header_lines(&tree, "lib.R", &["imports-written"]),
            [
                "imports-written lib.m lib.m.PP.B..lib.p.B lib.m.PP.B.RR.D..lib.q.D lib.m.PP.B.RR.D.SS.E..lib.r.E"
            ],
            "{pp}"
        );
    }
}

/// Where the child cannot be had, the path is refused for the loader's reason, in the same words whether or not another declaration names the child by its own path: a child that needs the
/// reader, and a child whose `mod` line is not `pub`. So it is from nothing, filling a cache and over it.
#[test]
fn a_child_behind_a_row_that_cannot_be_had_is_refused_alike_whatever_else_the_file_names() {
    let of_t = |tree: &Tree| -> Vec<String> {
        let said = [false, true, true].map(|cache| {
            let all = refused_in(tree, &["R"], cache).into_iter();
            let of_t: Vec<String> = (all.filter(|(name, _)| name == "lib.R.t"))
                .map(|(_, why)| why)
                .collect();
            of_t
        });
        assert!(said[0] == said[1] && said[0] == said[2], "{said:?}");
        said[0].clone()
    };
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
        let text = format!(
            "{header}abbrev pub base : Type 1\nbase = Type 0\n\nabbrev pub t : Type 1\nt = {pp}.B.x\n"
        );
        let [alone, _, beside_a_path] = beside_other_mentions(&text, "x");
        let said = [alone, beside_a_path].map(|reader| {
            let needs_the_reader = "from lib.R use base\n\nabbrev pub x : Type 1\nx = base\n";
            let tree = passed_on_with_a_child(&format!("cycle-{n}"), needs_the_reader, &reader);
            let in_a_cycle = of_t(&tree);
            let tree = passed_on_with_a_child(&format!("private-{n}"), X, &reader);
            std::fs::write(tree.path("src/p.antt"), "mod B\n").unwrap();
            [in_a_cycle, of_t(&tree)]
        });
        assert_eq!(said[0], said[1], "{pp}");
        let [in_a_cycle, private] = &said[0];
        assert!(
            in_a_cycle.len() == 1
                && in_a_cycle[0].contains(
                    "module `lib.m.PP.B`: import cycle: `lib.p.B` already needs this module, `lib.R`"
                ),
            "{pp}: {in_a_cycle:?}"
        );
        assert!(
            private.len() == 1
                && private[0].contains(
                    "module `lib.p.B` is private to `lib.p` and the modules below it: to be named from `lib.R` it wants `pub mod B` in `lib.p`"
                ),
            "{pp}: {private:?}"
        );
    }
}

/// A row that a glob brings is a row like any other: `lib.S` has `pub from lib.S.C use *`, and its child `C` passes `lib.p` on as `PP`. From `PP` a path goes down in a reader of `lib.S`, and in
/// `lib.S` itself, whose header does not show the name.
#[test]
fn a_path_goes_down_from_a_module_that_a_glob_passes_on() {
    for (n, (header, pp)) in [
        ("use lib.S.PP as Q2\n\n", "Q2"),
        ("use lib.S\n\n", "S.PP"),
        ("", "lib.S.PP"),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.x\n");
        for (k, reader) in beside_other_mentions(&text, "x").iter().enumerate() {
            let tree = Tree::new(
                &format!("below-a-globs-row-{n}-{k}"),
                &[
                    LIB,
                    ("src/p.antt", "pub mod B\n"),
                    ("src/p/B.antt", X),
                    (
                        "src/S.antt",
                        "pub mod C\npub from lib.S.C use *\n\nabbrev pub s : Type 1\ns = PP.B.x\n",
                    ),
                    ("src/S/C.antt", "pub use lib.p as PP\n"),
                    ("src/R.antt", reader),
                ],
            );
            for cache in [false, true, true] {
                assert_eq!(
                    refused_in(&tree, &["R"], cache),
                    [],
                    "{reader}cache: {cache}"
                );
            }
        }
    }
}

/// A check over a cache says what a check from nothing says, after each edit that moves where such a path leads: the row comes to denote another module; the child's `mod` line loses its
/// `pub`, and gets it back; the child goes.
#[test]
fn a_path_behind_a_row_is_read_alike_over_a_cache_and_from_nothing_after_edits() {
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
        let reader = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.x\n");
        let tree = Tree::new(
            &format!("edits-below-a-row-{n}"),
            &[
                LIB,
                ("src/p.antt", "pub mod B\n"),
                ("src/p/B.antt", X),
                ("src/q.antt", "pub mod B\n"),
