













                         pub record Pair : Type 1 where\n  pub fst : Type 0\n";
                        "pub mod C\npub from lib.S.C use *\n\nabbrev pub s : Type 1\ns = PP.B.x\n",
                        "src/S.antt",
                    "antt-project.json",
                    "module `lib.m.PP.B`: import cycle: `lib.p.B` already needs this module, `lib.R`"
                    "module `lib.p.B` is private to `lib.p` and the modules below it: to be named from `lib.R` it wants `pub mod B` in `lib.p`"
                    "std/antt-project.json",
                    "{reader}cache: {cache}"
                    (
                    ("src/p.antt", "pub mod B\n"),
                    ("src/p/B.antt", X),
                    ("src/R.antt", reader),
                    ("src/S/C.antt", "pub use lib.p as PP\n"),
                    (refused_in(&tree, &["R"], cache).into_iter()).map(|r| (pp, k, cache, r)),
                    ),
                    [],
                    LIB,
                    r#"{"name": "app", "src": "app", "mounts": {"std": "std"}}"#,
                    r#"{"name": "std", "src": ".", "mounts": {"core": "../core"}}"#,
                    refused_in(&tree, &["R"], cache),
                "antt-project.json",
                "antt-project.json",
                "antt-project.json",
                "app/R.antt",
                "core/Top.antt",
                "core/Top.antt",
                "facade/antt-project.json",
                "from core.Opt use f, mkf\n\nabbrev pub h : Type 0\nh = f\n\nabbrev pub v : f\nv = mkf\n",
                "from core.Opt use f\n\nabbrev pub h : Type 1\nh = f\n",
                "imports-written lib.m lib.m.PP.B..lib.p.B lib.m.PP.B.RR.D..lib.q.D lib.m.PP.B.RR.D.SS.E..lib.r.E"
                "pub use core.Opt\npub from core.Rec use Opt\npub use core.Top\n",
                "std/antt-project.json",
                "std/antt-project.json",
                "std/Lib.antt",
                "use facade.m.PP as Q2\n\npub w : Q2.R\nw = Q2.R.f\n\npub v : facade.m.PP.R\nv = facade.m.PP.R.f\n",
                "{pp} {k}: each is taken from its checked file"
                "{pp}: {what}, once more"
                && in_a_cycle[0].contains(
                && private[0].contains(
                &[
                &format!("below-a-globs-row-{n}-{k}"),
                (
                (
                ("app/R.antt", &reader("")),
                ("core/antt-project.json", r#"{"name": "core", "src": "."}"#),
                ("core/Opt.antt", &format!("pub mod Map\n\n{}", def("f"))),
                ("core/Opt/Map.antt", &def("g")),
                ("src/m.antt", "pub use lib.p as PP\n"),
                ("src/m.antt", "pub use lib.p as PP\n"),
                ("src/p.antt", "pub mod B\n"),
                ("src/p.antt", "pub mod B\n"),
                ("src/p/B.antt", "pub use lib.q as RR\n"),
                ("src/p/B.antt", X),
                ("src/q.antt", "pub mod B\n"),
                ("src/q.antt", "pub mod D\n"),
                ("src/q/B.antt", X),
                ("src/q/D.antt", "pub use lib.r as SS\n"),
                ("src/r.antt", "pub mod E\n"),
                ("src/R.antt", &reader),
                ("src/R.antt", &reader),
                ("src/r/E.antt", X),
                ("std/Lib.antt", "pub use core.Opt\n"),
                ),
                ),
                ),
                ),
                );
                );
                .collect();
                .map(|(_, why)| why)
                ],
                assert_eq!(
                LIB,
                LIB,
                modules, taken,
                r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
                r#"{"name": "app", "src": "app", "mounts": {"std": "std"}}"#,
                r#"{"name": "app", "src": "app", "mounts": {"std": "std"}}"#,
                r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
                r#"{"name": "std", "src": ".", "mounts": {"core": "../core"}}"#,
                r#"{"name": "std", "src": ".", "mounts": {"core": "../core"}}"#,
                refused.extend(
                refused_in(&tree, &["R"], true),
                warm,
             mod _ (r : {pp}.B.Pair) where\n  open r use fst\n\n  pub first : Type 0\n  first = fst\n"
             pub flip : {pp}.B.Two → {pp}.B.Two\nflip {pp}.B.ff = {pp}.B.tt\nflip {pp}.B.tt = {pp}.B.ff\n\n\
             pub u : Type 1\nunfolding {pp}.B.x\nu = Type 0\n\n\
            "",
            "abbrev pub t : Type 1\nt = lib.m.PP.B.x\n\nabbrev pub u : Type 1\nu = lib.p.B.x\n"
            "abbrev std : Type 1\nstd = Type 0\n\n",
            "imports-written lib.m lib.m.PP.B..lib.p.B lib.p.B",
            "imports-written lib.m lib.m.PP.B..lib.p.B",
            "imports-written lib.m lib.m.PP.B..lib.p.B",
            "package.std.Opt.Map.g",
            "paths lib.m.PP.B.x 26 38 w lib.p.B.x 66 75 w"
            "paths lib.m.PP.B.x 26 38 w"
            "paths lib.m.PP.B.x 46 52 p"
            "stated-beside",
            "stated-plain",
            "stated-q",
            "std.Opt.Map.g",
            "the-help-through-a-row",
            "unfoldable ",
            "unfoldable ",
            "use lib.m.PP as Q2\n\nabbrev pub t : Type 1\nt = Q2.B.x\n"
            "use lib.p as Q\n\nabbrev pub t : Type 1\nt = Q.B.x\n"
            "{header}abbrev pub base : Type 1\nbase = Type 0\n\nabbrev pub t : Type 1\nt = {pp}.B.x\n"
            "{header}abbrev pub t : Type 1\nt = {pp}.B.x\n\n\
            "{pp}"
            "{pp}"
            "{pp}"
            "{pp}: {in_a_cycle:?}"
            "{pp}: {private:?}"
            &[
            &[
            &[
            &format!("edits-below-a-row-{n}"),
            &format!("rows-in-a-chain-{n}"),
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("app/R.antt", "q : std.Top.h → Type 0\nq x = x\n"),
            ("app/S.antt", S),
            ("core/antt-project.json", r#"{"name": "core", "src": "."}"#),
            ("core/antt-project.json", r#"{"name": "core", "src": "."}"#),
            ("core/Opt.antt", "pub data f : Type 0 where\n  mkf : f\n"),
            ("core/Opt.antt", "unfoldable pub f : Type 1\nf = Type 0\n"),
            ("core/Rec.antt", ""),
            ("core/Rec.antt", "pub data Opt : Type 0 where\n  f : Opt\n"),
            ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#),
            ("deep/p.antt", "pub data R : Type 0 where\n  f : R\n"),
            ("facade/m.antt", "pub use deep.p as PP\n"),
            ("std/Lib.antt", ""),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            );
            // (as the file that is checked by name, whose text is read at the end of the order)
            [
            ["imports-written lib.m lib.m.PP.B..lib.p.B"],
            ["imports-written lib.m lib.m.PP.B..lib.q.B"],
            [in_a_cycle, of_t(&tree)]
            ],
            ],
            ],
            ],
            assert!(check_file(&tree, "app/R.antt").accepted(), "{line}");
            assert!(file.accepted(), "{pp} {k}: {:?}", file.stopped);
            assert_eq!(
            assert_eq!(
            assert_eq!(refused_in(&tree, &["R"], cache), [], "{pp}, cache: {cache}");
            assert_eq!(warm, refused_in(&tree, &["R"], false), "{pp}: {what}");
            for cache in [false, true, true] {
            for cache in [false, true, true] {
            header_lines(&tree, "lib.R", &["imports-written"]),
            in_a_cycle.len() == 1
            let (_, modules) = roots_checked(&tree, &["R"], true);
            let all = refused_in(tree, &["R"], cache).into_iter();
            let file = check_file(&tree, "src/R.antt");
            let in_a_cycle = of_t(&tree);
            let needs_the_reader = "from lib.R use base\n\nabbrev pub x : Type 1\nx = base\n";
            let of_t: Vec<String> = (all.filter(|(name, _)| name == "lib.R.t"))
            let taken = ["lib.R", "lib.m", "lib.p", "lib.p.B"].map(|m| (m.to_string(), true));
            let tree = passed_on_with_a_child(&format!("below-a-row-{n}-{k}"), CHILD, reader);
            let tree = passed_on_with_a_child(&format!("cycle-{n}"), needs_the_reader, &reader);
            let tree = passed_on_with_a_child(&format!("private-{n}"), X, &reader);
            let tree = Tree::new(
            let warm = refused_in(&tree, &["R"], true);
            needs(),
            needs(),
            of_t
            private.len() == 1
            Some("unfolding package.std.Opt.Map.g"),
            Some("unfolding std.Opt.Map.g"),
            std::fs::write(tree.path("app/R.antt"), reader(&format!("{line}\n"))).unwrap();
            std::fs::write(tree.path("src/p.antt"), "mod B\n").unwrap();
            warm.len()
            |on_the_line: &str| format!("{block}q : {path} → Type 0\n{on_the_line}q x = x\n");
            }
            }
        "a-member-behind-a-row-undeclared",
        "covered-and-shared",
        "covered-behind-a-row",
        "{modules:?}"
        "{said}"
        &[
        &[
        &[
        (
        (
        ("", "lib.S.PP"),
        ("f", None),
        ("g", Some("std.Opt.f")),
        ("g", Some("std.Opt.f")),
        ("std.Opt.f", "unfoldable ", "", Some("unfolding std.Opt.f")),
        ("std.Opt.Map.g", "", "", None),
        ("use lib.S.PP as Q2\n\n", "Q2"),
        ("use lib.S\n\n", "S.PP"),
        (file.normal_form_shared("s", S, stack).ok()).map(|shared| shared.text)
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        [
        [
        [
        ["imports-written lib.p lib.p.B", "paths Q.B.x 42 47 w"]
        ]
        ]
        ]
        ],
        ],
        ],
        assert!(
        assert!(
        assert!(line || !words.contains("std.Opt.f"), "{words}");
        assert!(said[0] == said[1] && said[0] == said[2], "{said:?}");
        assert!(told[0] == told[1] && told[0] == told[2], "{told:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(both("as laid"), 0);
        assert_eq!(both("the child is `pub` again"), 0);
        assert_eq!(both("the child is gone"), 1);
        assert_eq!(both("the child is private"), 1);
        assert_eq!(both("the row denotes another module"), 0);
        assert_eq!(help.and_then(|h| h.line.as_deref()), line, "{path}");
        assert_eq!(help.and_then(|h| h.line.clone()), line, "{member}");
        assert_eq!(line, written.is_some(), "{words}");
        assert_eq!(refused_in(&tree, &["R"], cache), [], "cache: {cache}");
        assert_eq!(refused_in(&tree, &["R"], cache), [], "cache: {cache}");
        assert_eq!(refused_in(&tree, &["R"], true), [], "{reader}");
        assert_eq!(said[0], said[1], "{pp}");
        for (k, reader) in beside_other_mentions(&text, "x").iter().enumerate() {
        for (k, reader) in beside_other_mentions(&text, "x").iter().enumerate() {
        for cache in [false, true, true] {
        header_lines(&tree, "lib.R", &["paths", "imports-written"])
        if let Some(line) = line {
        let [alone, _, beside_a_path] = beside_other_mentions(&text, "x");
        let [in_a_cycle, private] = &said[0];
        let both = |what: &str| {
        let def = |name: &str| format!("{mark}pub {name} : Type 1\n{name} = Type 0\n");
        let file = check_file(&tree, "app/R.antt");
        let file = check_file(&tree, "app/R.antt");
        let file = crate::session::check_path(&path, S, opts(stack));
        let help = (file.decls.iter()).find_map(|d| d.unfolding_help.as_deref());
        let help = (file.decls.iter()).find_map(|d| d.unfolding_help.as_deref());
        let line = words.contains("from std.Opt use f");
        let line = written.map(|path| format!("unfolding {path}"));
        let needs = || header_lines(&tree, "lib.R", &["imports-written"]);
        let reader =
        let reader = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.RR.D.SS.E.x\n");
        let reader = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.x\n");
        let rec = format!("pub data Opt : Type 0 where\n  {member} : Opt\n");
        let said = [alone, beside_a_path].map(|reader| {
        let said = [false, true, true].map(|cache| {
        let text = format!(
        let text = format!(
        let text = format!("{header}abbrev pub t : Type 1\nt = {pp}.B.x\n");
        let told = [true, false, true].map(|cache| refused_in(&tree, &["R"], cache));
        let tree = passed_on_with_a_child(tag, X, reader);
        let tree = Tree::new(
        let tree = Tree::new(
        let tree = Tree::new(
        let words = format!("{:?}", told[0]);
        lines(
        lines(
        lines(
        lines("stated-whole", "abbrev pub t : Type 1\nt = lib.m.PP.B.x\n"),
        modules.contains(&("app.R".to_string(), true)),
        said.contains("expected type `Opt`") && said.contains("add: from std use Opt)"),
        said[0].clone()
        std::fs::remove_file(tree.path("src/q/B.antt")).unwrap();
        std::fs::write(tree.path("core/Rec.antt"), rec).unwrap();
        std::fs::write(tree.path("src/m.antt"), "pub use lib.q as PP\n").unwrap();
        std::fs::write(tree.path("src/q.antt"), "").unwrap();
        std::fs::write(tree.path("src/q.antt"), "mod B\n").unwrap();
        std::fs::write(tree.path("src/q.antt"), "pub mod B\n").unwrap();
        }
        }
        }
        }
        });
        });
        };
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .enumerate()
    .into_iter()
    // (and the type that shares the module's name is written by that name)
    // (from a qualifier whose line names its module by `mod` lines the tree can follow the name as it is written)
    ]
    ] {
    ] {
    assert!(
    assert!(
    assert!(said.starts_with("module `lib.m`: has errors"), "{said}");
    assert!(text.contains("use std.Opt as Opt'\n"), "{text}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(refused, []);
    assert_eq!(refused_in(&tree, &["S"], false), []);
    const CHILD: &str = "unfoldable pub x : Type 1\nx = Type 0\n\npub data Two : Type 0 where\n  ff tt : Two\n\n\
    const S: &str = "pub s : std.Top.h\ns = std.Top.v\n";
    for (member, written) in [
    for (n, (header, pp)) in [
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
    for (n, (header, pp)) in THROUGH_A_ROW.into_iter().enumerate() {
    for (path, mark, block, line) in [
    for cache in [false, true, true] {
    for cache in [false, true, true] {
    let (_, modules) = roots_checked(&tree, &["R"], true);
    let holder = "pub use lib.p as PP\npub from lib.p use gone\n";
    let lines = |tag: &str, reader: &str| {
    let mut refused = Vec::new();
    let of_t = |tree: &Tree| -> Vec<String> {
    let pasted = "from std use Opt\n\nt : Opt → std.Opt\nt x = x\n";
    let path = tree.path("app/S.antt");
    let reader = "use lib.m as lib\n\nabbrev pub t : Type 1\nt = lib.PP.B.x\n";
    let said = format!("{:?}", refused_in(&tree, &["S"], false));
    let said = stopped.map(|e| e.message.finding()).unwrap_or_default();
    let std = "pub use core.Opt\npub from core.Rec use Opt\npub use core.Top\n";
    let stopped = check_file(&tree, "src/R.antt").stopped;
    let text = antt_terms::with_large_stack(move |stack| {
    let text = text.expect("it is printed");
    let tree = passed_on_with_a_child("a-holder-with-errors", X, "from lib.m.PP.B use x\n");
    let tree = passed_on_with_a_child("below-a-row-covered", X, reader);
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    std::fs::write(tree.path("app/S.antt"), "t : std.Opt\nt = Type 0\n").unwrap();
    std::fs::write(tree.path("app/S.antt"), pasted).unwrap();
    std::fs::write(tree.path("src/m.antt"), holder).unwrap();
    std::fs::write(tree.path("std/Lib.antt"), std).unwrap();
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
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
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Down from a module that another passes on: a child behind a row, by whatever else the file names.
/// `lib.S` itself, whose header does not show the name.
/// `pub`, and gets it back; the child goes.
/// `std` passes on a module and a type under one name, and the type has a member `f`, so `std.Opt.f` is that member. Neither a print, nor the `use` line under it, nor the unfolding
/// A check over a cache says what a check from nothing says, after each edit that moves where such a path leads: the row comes to denote another module; the child's `mod` line loses its
/// A module that is passed on is walked like the module itself: from `PP`, after `pub use lib.p as PP`, a path goes down to `lib.p`'s child by its `mod` line, and
/// A path may go through one row after another, with a child behind each. The walk needs the table of each child, so each is fetched, and not the last alone.
/// A row that a glob brings is a row like any other: `lib.S` has `pub from lib.S.C use *`, and its child `C` passes `lib.p` on as `PP`. From `PP` a path goes down in a reader of `lib.S`, and in
/// A text that writes its own `use` lines names such an item behind another name for the module.
/// admitted. It gives none for a definition that the file may not unfold.
/// An item's member is named through a row into a library that the reader's does not declare, and the reader is taken from its checked file.
/// help writes the module's `f` so. They do while the type has no such member; over a cache as from nothing.
/// pattern and for the record of an `open`; from nothing, filling a cache and over it.
/// qualifier's place, behind `package`. A later run asks the loader where that leads, and so has the child at load.
/// reader, and a child whose `mod` line is not `pub`. So it is from nothing, filling a cache and over it.
/// the child is fetched for it. Whether the path is admitted does not hang on what else the file names. So it is in a term, on an `unfolding` line, in a
/// The unfolding help writes a definition by the way through a module that passes its module on, where the file cannot write the module's own path. The line that it gives is
/// What a name stands for behind a row begins at the libraries, whatever the file's own header brings under the library's name.
/// What the checked file of a reader states of such a path: the name as it is written; or, if it begins at a qualifier that came through a row, with the line's path in the
/// Where the child cannot be had, the path is refused for the loader's reason, in the same words whether or not another declaration names the child by its own path: a child that needs the
/// Where the module that has the row is refused, a line that goes down from the row is refused for want of it.
fn a_checked_file_states_what_a_path_stands_for_behind_a_row() {
fn a_child_behind_a_row_that_cannot_be_had_is_refused_alike_whatever_else_the_file_names() {
fn a_line_down_from_a_row_of_a_module_with_errors_is_refused() {
fn a_path_behind_a_row_is_read_alike_over_a_cache_and_from_nothing_after_edits() {
fn a_path_goes_down_behind_each_of_several_rows() {
fn a_path_goes_down_from_a_module_that_a_glob_passes_on() {
fn a_path_goes_down_from_a_module_that_is_passed_on_whatever_else_the_file_names() {
fn a_shared_normal_form_names_a_covered_item_behind_another_name_for_its_module() {
fn an_item_is_not_written_by_a_path_that_a_member_covers() {
fn an_items_member_is_named_through_a_row_into_a_library_that_is_not_declared() {
fn the_unfolding_help_writes_a_definition_by_the_way_through_a_row() {
fn what_a_path_stands_for_behind_a_row_begins_at_the_libraries() {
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
