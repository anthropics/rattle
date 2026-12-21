// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a checked file lists of the walk, edits over a cache, and readings that do not settle.

use super::*;

/// A step at which the tree has no child lists nothing: an item's member, `Q.R.f`, a name through a row, `Q.AA.x`, and an item's member behind the row, `Q.AA.R2.g`. The row's module is not
/// imported for it. (The reader here stands beside that module. One that is the module, or stands below it, asks for it.) That the module has no such child need not be held by a listed path: its table can have nothing spelled like a child, so what the reader
/// records of the table holds it ([`a_child_that_comes_beside_an_item_of_its_spelling_is_seen_over_a_cache`]).
#[test]
fn a_step_at_which_the_tree_has_no_child_lists_nothing() {
    let reader = "use lib.D as Q\n\npub s : Type 0\ns = Q.R\n\npub t : Q.R\nt = Q.R.f\n\nabbrev pub u : Type 1\nu = Q.AA.x\n\n\
                  pub v : Q.AA.R2\nv = Q.AA.R2.g\n";
    let tree = Tree::new(
        "no-child-no-listing",
        &[
            LIB,
            (
                "src/D.antt",
                "pub use lib.A as AA\n\npub data R : Type 0 where\n  f : R\n",
            ),
            (
                "src/A.antt",
                &format!("{X}\npub data R2 : Type 0 where\n  g : R2\n"),
            ),
            ("src/Z.antt", reader),
        ],
    );
    assert_eq!(refused_in(&tree, &["Z"], true), []);
    assert_eq!(
        header_lines(&tree, "lib.Z", &["imports-written", "paths"]),
        ["imports-written lib.D", "paths "]
    );
    // (a child that a line of the module's own header brings under its name is at hand with the header: a name of two names behind it asks for nothing)
    let tree = Tree::new(
        "a-child-that-a-line-brings",
        &[
            LIB,
            (
                "src/D.antt",
                "pub mod K\nuse lib.D.K\n\nabbrev pub t : Type 1\nt = K.x\n",
            ),
            ("src/D/K.antt", X),
        ],
    );
    assert_eq!(refused_in(&tree, &["D"], true), []);
    assert_eq!(header_lines(&tree, "lib.D", &["paths"]), ["paths "]);
}

/// A check over a cache says what a check from nothing says when a child comes to a module beside an item of its spelling, under a reader that is kept. Until then the reader's name was the
/// item's member; from then on the step is the child's, and the item's declaration is refused for the clash, with a plain spelling and with an escape: so the module's
/// table moves, and the reader is held to what it read there. Then the child goes again.
#[test]
fn a_child_that_comes_beside_an_item_of_its_spelling_is_seen_over_a_cache() {
    // (each place where a check over the cache and one from nothing differ, or where either says something else than is expected)
    let mut amiss: Vec<String> = Vec::new();
    for (n, (item, file)) in [("R", "src/D/R.antt"), ("a_b", "src/D/a_b.antt")]
        .into_iter()
        .enumerate()
    {
        for (k, (header, d_written)) in D_AS_WRITTEN.into_iter().enumerate() {
            let d = format!("pub data {item} : Type 0 where\n  f : {item}\n\n{Y}");
            let reader = format!("{header}pub t : {d_written}.{item}\nt = {d_written}.{item}.f\n");
            let tree = Tree::new(
                &format!("a-child-comes-{n}-{k}"),
                &[
                    LIB,
                    ("src/D.antt", &d),
                    ("src/X.antt", "pub use lib.D as DD\n"),
                    ("src/Z.antt", &reader),
                ],
            );
            let of_the_reader = |cache: bool| -> Vec<(String, String)> {
                let all = refused_in(&tree, &["Z"], cache).into_iter();
                all.filter(|(name, _)| name.starts_with("lib.Z.")).collect()
            };
            let mut both = |what: &str, refused: usize| {
                let said = [true, false, true].map(of_the_reader);
                if said[0] != said[1] || said[0] != said[2] || said[1].len() != refused {
                    amiss.push(format!("{d_written}.{item}.f, {what}: {said:?}"));
                }
            };
            both("as laid", 0);
            std::fs::create_dir_all(tree.path("src/D")).unwrap();
            std::fs::write(tree.path(file), "abbrev pub f : Type 1\nf = Type 0\n").unwrap();
            std::fs::write(tree.path("src/D.antt"), format!("pub mod {item}\n\n{d}")).unwrap();
            both("the child has come", 1);
            std::fs::write(tree.path("src/D.antt"), &d).unwrap();
            std::fs::remove_file(tree.path(file)).unwrap();
            both("the child has gone", 0);
        }
    }
    assert_eq!(amiss, [""; 0]);
}

/// A refused definition turns into a constructor of a refused type, under a module that passes the name on: that module is read anew. (Its checked file was taken, and failed to load.)
#[test]
fn a_refused_row_that_changes_its_kind_is_seen_over_a_cache() {
    let files = [
        LIB,
        ("src/D.antt", "pub f : Nope\nf = Type 0\n"),
        ("src/X.antt", "pub from lib.D use f\n"),
        ("src/Z.antt", "pub u : Type 1\nu = lib.X.f\n"),
    ];
    let tree = Tree::new("a-refused-row-changes", &files);
    assert_eq!(refused_in(&tree, &["Z"], true).len(), 2);
    let data = "pub data T : Nope where\n  f : T\n";
    std::fs::write(tree.path("src/D.antt"), data).unwrap();
    let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
    assert_eq!(said[0], said[1]);
}

/// A private child comes beside a data type that was refused already, so the table stays as it was. A `use` line that went on behind the type's name is barred now.
#[test]
fn a_use_line_that_a_new_child_bars_is_seen_over_a_cache() {
    let d = "pub data R : Type 0 where\n  f : R\n  f : R\n";
    let x = "pub from lib.D use R, R.f\n";
    let files = [LIB, ("src/D.antt", d), ("src/X.antt", x)];
    let tree = Tree::new("a-child-bars-a-line", &files);
    let _ = told_with_holes(&tree, &["X"], true);
    std::fs::create_dir_all(tree.path("src/D")).unwrap();
    std::fs::write(tree.path("src/D/R.antt"), "").unwrap();
    std::fs::write(tree.path("src/D.antt"), format!("mod R\n\n{d}")).unwrap();
    let stopped = |cache| {
        let told = told_with_holes(&tree, &["X"], cache).into_iter();
        told.filter(|(module, ..)| module == "lib.X")
            .find_map(|(_, stopped, _)| stopped)
    };
    let (warm, cold) = (stopped(true), stopped(false));
    assert!(warm.is_some() && warm == cold, "{warm:?} {cold:?}");
}

/// So too where the reader may not name the child that comes: a private one, and a `pub` one in a library that the reader's own library does not declare. No path of the reader's leads there, before
/// or after. The item's declaration is refused for the clash, so the table moves.
#[test]
fn a_kept_reader_is_read_anew_when_a_child_comes_that_it_may_not_name() {
    let child = "abbrev pub f : Type 1\nf = Type 0\n";
    // a private child
    let d = "pub record r_s : Type 2 where\n  pub f : Type 1\n\nabbrev pub rv : r_s\nrv = record { f = Type 0 }\n";
    let tree = Tree::new(
        "a-private-child-comes",
        &[
            LIB,
            ("src/D.antt", d),
            (
                "src/Z1.antt",
                "use lib.D as Q\n\nabbrev pub a1 : Type 1\na1 = Q.r_s.f Q.rv\n",
            ),
            (
                "src/Z4.antt",
                "abbrev pub a1 : Type 1\na1 = lib.D.r_s.f lib.D.rv\n",
            ),
        ],
    );
    assert_eq!(refused_in(&tree, &["Z1", "Z4"], true), []);
    std::fs::create_dir_all(tree.path("src/D")).unwrap();
    std::fs::write(tree.path("src/D/r_s.antt"), child).unwrap();
    std::fs::write(tree.path("src/D.antt"), format!("mod r_s\n\n{d}")).unwrap();
