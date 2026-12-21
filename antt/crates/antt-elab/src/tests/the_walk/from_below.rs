// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a file sees through a row of a module that it stands below, in a declaration and on a `use` line, and a step to a child before an item of its
//! spelling.

use super::*;

/// Who may see a name goes by where the reader stands, whatever the path. Through `DD`, after `pub use lib.D as DD`, a file below `lib.D` names what is private to
/// `lib.D`, as it does by `lib.D`'s own path; a file that stands elsewhere does not. Neither verdict hangs on whether another declaration names `lib.D` by its own path.
/// So it is in a term and on an `unfolding` line; by a whole path, behind a qualifier, and behind a qualifier for the row itself; from nothing, filling a cache and over it.
#[test]
fn through_a_passed_on_modules_name_a_file_sees_what_it_sees_by_the_modules_own_path() {
    for (n, (header, dd)) in [
        ("", "lib.X.DD"),
        ("use lib.X\n\n", "X.DD"),
        ("use lib.X.DD as Q\n\n", "Q"),
    ]
    .into_iter()
    .enumerate()
    {
        let alone = format!(
            "{header}abbrev pub g : Type 1\ng = {dd}.p\n\npub h : Type 1\nunfolding {dd}.p\nh = Type 0\n"
        );
        let beside = format!("{alone}\nabbrev pub other : Type 1\nother = lib.D.y\n");
        let outside = [alone, beside].map(|text| {
            let tree = a_private_name_behind_a_row(&format!("private-behind-a-row-{n}"), &text);
            for cache in [false, true, true] {
                assert_eq!(
                    refused_in(&tree, &["D.K"], cache),
                    [],
                    "{text}cache: {cache}"
                );
            }
            let said = [false, true, true].map(|cache| refused_in(&tree, &["Out"], cache));
            assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
            said[0].clone()
        });
        assert_eq!(outside[0], outside[1], "{dd}");
        let names: Vec<&str> = outside[0].iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["lib.Out.g", "lib.Out.h"], "{dd}");
        for (_, why) in &outside[0] {
            assert!(
                why.contains("it is private to `lib.D` and the modules below it"),
                "{dd}: {why}"
            );
        }
    }
}

/// The readings of a text settle where its own view of a module shows more than the row through which it comes there. `lib.p.K` comes to `lib.p` through `PP`, and
/// `lib.n.K` to `lib.n` through `PP` and then `NX`. What follows is private to that module: a row `W` that denotes `lib.q`, behind which a child is fetched; a record; a definition. A
/// first form went by the row's view until something had the module fetched, and by the file's own from then on. The two asked for different modules, an edge came and went, and the
/// module's turn began again until antt gave up with a panic; beside a declaration that named the module by its own path the same text was admitted.
#[test]
fn the_readings_settle_where_the_files_own_view_shows_more_than_the_row() {
    const PRIVATE: &str = "pub mod K\nuse lib.q as W\n\nrecord S : Type 1 where\n  fld : Type 0\n\nsecret : Type 1\nsecret = Type 0\n\n\
                           abbrev pub y : Type 1\ny = Type 0\n";
    for (n, (reader, header, pp)) in [
        ("p", "", "lib.m.PP"),
        ("p", "", "package.lib.m.PP"),
        ("p", "use lib.m\n\n", "m.PP"),
        ("p", "use lib.m.PP as Q2\n\n", "Q2"),
        ("n", "", "lib.m.PP.NX"),
        ("n", "use lib.m.PP as Q2\n\n", "Q2.NX"),
    ]
    .into_iter()
    .enumerate()
    {
        let alone = format!(
            "{header}abbrev pub t : Type 1\nt = {pp}.W.B.x\n\npub u : Type 1\nunfolding {pp}.W.B.x\nu = Type 0\n\n\
             pub f : {pp}.S → Type 0\nf = {pp}.S.fld\n\npub no : Type 1\nno = {pp}.secret.z\n"
        );
        let beside = format!("{alone}\nabbrev pub other : Type 1\nother = lib.{reader}.y\n");
        let said = [alone, beside].map(|text| {
            let (p, n_) = (
                format!("pub use lib.n as NX\n{PRIVATE}"),
                PRIVATE.to_string(),
            );
            let tree = Tree::new(
                &format!("own-view-behind-a-row-{n}"),
                &[
                    LIB,
                    ("src/m.antt", "pub use lib.p as PP\n"),
                    ("src/p.antt", &p),
                    ("src/n.antt", &n_),
                    (&format!("src/{reader}/K.antt"), &text),
                    ("src/q.antt", "pub mod B\n"),
                    ("src/q/B.antt", "unfoldable pub x : Type 1\nx = Type 0\n"),
                ],
            );
            let root = format!("{reader}.K");
            let said = [false, true, true].map(|cache| refused_in(&tree, &[&root], cache));
            assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
            said[0].clone()
        });
        assert_eq!(said[0], said[1], "{pp}");
        let refused: Vec<&str> = said[0].iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            refused,
            [format!("lib.{reader}.K.no")],
            "{pp}: {:?}",
            said[0]
        );
    }
}

/// From below the row's module a path goes down to that module's children too, `pub` or not, with nothing else in the file that names them: as by the module's own path, the
/// module itself is only passed. So through a row for the library's root, below which every file of the library stands.
#[test]
fn from_below_the_rows_module_a_path_goes_down_to_its_children() {
    for (header, path) in [
        ("", "lib.m.PP.B.x"),
        ("", "lib.m.PP.Hid.x"),
        ("use lib.m.PP as Q2\n\n", "Q2.B.x"),
        ("use lib.m.PP as Q2\n\n", "Q2.Hid.x"),
        ("", "lib.m.Root.p.B.x"),
        ("use lib.m.Root as L\n\n", "L.p.B.x"),
    ] {
        let text = format!("{header}abbrev pub t : Type 1\nt = {path}\n");
        let tree = Tree::new(
            "children-from-below",
            &[
                LIB,
                ("src/m.antt", "pub use lib.p as PP\npub use lib as Root\n"),
                ("src/p.antt", "pub mod K\npub mod B\nmod Hid\n"),
                ("src/p/K.antt", &text),
                ("src/p/B.antt", X),
                ("src/p/Hid.antt", X),
            ],
        );
        for cache in [false, true, true] {
            assert_eq!(
                refused_in(&tree, &["p.K"], cache),
                [],
                "{text}cache: {cache}"
            );
        }
    }
}

/// Where such a child cannot be had, here because it needs the reader, the path is told the loader's reason. The walk has ended at a module of which it has no table, and what the row
/// shows of that module answers for the words.
#[test]
fn from_below_the_rows_module_a_child_that_cannot_be_had_is_told_why() {
    for (header, path) in [
        ("", "lib.m.PP.B.x"),
        ("use lib.m\n\n", "m.PP.B.x"),
        ("use lib.m.PP as Q2\n\n", "Q2.B.x"),
    ] {
        let text = format!(
            "{header}abbrev pub base : Type 1\nbase = Type 0\n\nabbrev pub t : Type 1\nt = {path}\n"
        );
        let tree = Tree::new(
            "a-cycle-from-below",
            &[
                LIB,
                ("src/m.antt", "pub use lib.p as PP\n"),
                ("src/p.antt", "pub mod K\npub mod B\n"),
                ("src/p/K.antt", &text),
                (
                    "src/p/B.antt",
                    "from lib.p.K use base\n\nabbrev pub x : Type 1\nx = base\n",
                ),
            ],
        );
        let why = format!(
            "`{path}`: module `lib.m.PP.B`: import cycle: `lib.p.B` already needs this module, `lib.p.K`"
        );
        for cache in [false, true, true] {
            assert_eq!(
                refused_in(&tree, &["p.K"], cache),
                [("lib.p.K.t".to_string(), why.clone())],
                "cache: {cache}"
            );
        }
    }
}

/// No reading goes by what the row shows where the file's own view is still to come. `lib.p` has a private type `N` with a constructor `M`, and passes `lib.z` on under the same spelling;
/// `lib.z` has a child `M`. To `lib.p.K`, `PP.N.M` is the constructor. By the row's view it would be the module `lib.z.M`, which would be fetched and checked for nothing.
#[test]
fn nothing_is_fetched_by_a_rows_view_where_the_files_own_view_is_to_come() {
    let tree = Tree::new(
        "no-reading-by-the-rows-view",
        &[
            LIB,
            ("src/m.antt", "pub use lib.p as PP\n"),
            (
                "src/p.antt",
                "pub mod K\nfrom lib.w use N\npub use lib.z as N\n",
            ),
            ("src/p/K.antt", "pub t : lib.w.N\nt = lib.m.PP.N.M\n"),
            ("src/w.antt", "pub data N : Type 0 where\n  M : N\n"),
            ("src/z.antt", "pub mod M\n"),
            ("src/z/M.antt", X),
        ],
    );
    assert_eq!(refused_in(&tree, &["p.K"], false), []);
    let pf = tree.path("antt-project.json");
    let opened: Vec<String> = antt_terms::with_large_stack(move |stack| {
        let p = crate::project::Project::read(&pf).expect("project file");
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let checked = check_modules(&["p.K".to_string()], &mut resolve, opts(stack));
        let checked = checked.expect("the session opens");
        (checked.modules.iter().chain(&checked.opened_for_nothing))
            .map(|m| m.name.clone())
            .collect()
    });
    assert!(opened.iter().any(|m| m == "lib.z"), "{opened:?}");
    assert!(!opened.iter().any(|m| m == "lib.z.M"), "{opened:?}");
}

/// Where names follow, a step goes to a child before an item of the child's spelling, with the module's table or without it. `lib.D` declares something spelled like its child: the declaration is
/// refused, and its name stands in the table all the same. The child passes `lib.D` on as `UP`. With no table of `lib.D` a path passes to the child, reaches `UP`, and has
/// `lib.D` fetched. If the item then stopped the walk, `UP` would not be reached, the edge would go, and so round. And what such a path means does not hang on whether another declaration names
/// `lib.D`: by the own path, through a row, behind a qualifier for the row and behind one for the module; from below and from beside.
#[test]
fn a_step_goes_to_a_child_before_an_item_of_its_spelling() {
    for (n, (line, child, file, beside_it)) in [
        (
            "pub mod",
            "a_b",
            "src/D/a_b.antt",
            "\na_b : Type 1\na_b = Type 0\n\n",
        ),
        (
            "pub mod",
            "K2",
            "src/D/K2.antt",
            "\nabbrev pub K2 : Type 1\nK2 = Type 0\n\n",
        ),
        (
            "pub mod",
            "K2",
            "src/D/K2.antt",
            "\npub data T : Type 0 where\n  K2 : T\n\n",
        ),
        (
            "pub mod",
            "K2",
            "src/D/K2.antt",
            "\nmod _ where\n  K2 : Type 1\n  K2 = Type 0\n\n",
        ),
        // (a row for the child too. The child then passes nothing on: `lib.D` needs it)
        (
            "pub mod",
            "a_b",
            "src/D/a_b.antt",
            "pub use lib.D.a_b\n\nabbrev pub a_b : Type 1\na_b = Type 0\n\n",
        ),
        // (a child that only `lib.D` and the modules below it may name)
        (
            "mod",
            "a_b",
            "src/D/a_b.antt",
            "\nabbrev pub a_b : Type 1\na_b = Type 0\n\n",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let d = format!("pub mod K\n{line} {child}\n{beside_it}{Y}");
        let has_a_row = beside_it.starts_with("pub use lib.D.");
        let below = ("src/D/K.antt", "D.K");
        let beside = ("src/Z.antt", "Z");
        for ((reader, root), header, d_written) in [
            (below, "", "lib.D"),
            (below, "", "lib.X.DD"),
            (below, "use lib.X.DD as Q\n\n", "Q"),
            (below, "use lib.D as Q\n\n", "Q"),
            (beside, "", "lib.D"),
            (beside, "", "lib.X.DD"),
            (beside, "use lib.X.DD as Q\n\n", "Q"),
            (beside, "use lib.D as Q\n\n", "Q"),
        ] {
            for (tail, admitted) in [("x", true), ("UP.y", true), ("UP.zz", false)] {
                if has_a_row && tail != "x" {
                    continue;
                }
                let admitted = admitted && (line == "pub mod" || root == below.1);
                let passes_on = match has_a_row {
                    true => "",
                    false => "pub use lib.D as UP\n\n",
                };
                let path = format!("{d_written}.{child}.{tail}");
                let alone = format!("{header}abbrev pub t : Type 1\nt = {path}\n");
                let with_a_mention =
                    format!("{alone}\nabbrev pub other : Type 1\nother = lib.D.y\n");
                let said = [alone, with_a_mention].map(|text| {
                    let tree = Tree::new(
                        &format!("a-child-and-an-item-{n}"),
                        &[
                            LIB,
                            ("src/D.antt", &d),
                            (file, &format!("{passes_on}{X}")),
                            ("src/X.antt", "pub use lib.D as DD\n"),
                            (reader, &text),
                        ],
                    );
                    let of_the_reader = |cache: bool| -> Vec<(String, String)> {
                        let all = refused_in(&tree, &[root], cache).into_iter();
                        all.filter(|(name, _)| name.starts_with(&format!("lib.{root}.")))
                            .collect()
                    };
                    let said = [false, true, true].map(of_the_reader);
                    assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
                    said[0].clone()
                });
                assert_eq!(said[0], said[1], "{d}{header}{path}");
                assert_eq!(
                    said[0].is_empty(),
                    admitted,
                    "{d}{header}{path}: {:?}",
                    said[0]
                );
            }
        }
    }
    // What a path means where both have an `x`: the child's, of type `Type 1`, and not the constructor of the type that is spelled like the child.
    for (header, p_written) in [("", "lib.P"), ("use lib.P as Q\n\n", "Q")] {
        for more in ["", "\nabbrev pub other : Type 1\nother = lib.P.y\n"] {
            let text = format!("{header}abbrev pub t : Type 1\nt = {p_written}.a_b.x\n{more}");
            let p = format!("pub mod a_b\n\npub data a_b : Type 0 where\n  x : a_b\n\n{Y}");
            let tree = Tree::new(
                "a-child-and-a-type",
                &[
                    LIB,
                    ("src/P.antt", &p),
                    ("src/P/a_b.antt", X),
                    ("src/R.antt", &text),
                ],
            );
            let of_the_reader: Vec<_> = (refused_in(&tree, &["R"], false).into_iter())
                .filter(|(name, _)| name.starts_with("lib.R."))
                .collect();
            assert_eq!(of_the_reader, [], "{text}");
        }
    }
}

/// A module has nothing else under the spelling of a child of its own, escaped or plain, but for a definition. Each other way to come by the pair is refused where it is written: a line of the header
/// stops the module, and a declaration is rejected.
#[test]
fn each_way_to_have_a_child_and_another_thing_of_one_spelling_is_refused() {
    for (s, file) in [("a_b", "src/D/a_b.antt"), ("K2", "src/D/K2.antt")] {
        for (line, beside_it) in [
            ("pub mod", format!("pub from lib.i use {s}\n")),
            ("pub mod", format!("from lib.i use {s}\n")),
            ("mod", format!("pub from lib.i use {s}\n")),
            (
                "pub mod",
                format!("pub use lib.D.{s}\npub from lib.i use {s}\n"),
            ),
            (
                "pub mod",
                format!("\npub data {s} : Type 0 where\n  x : {s}\n"),
            ),
            (
                "pub mod",
                format!("\npub data T : Type 0 where\n  {s} : T\n"),
            ),
            (
                "pub mod",
                format!("\nmod _ where\n  record {s} : Type 0 where\n"),
            ),
        ] {
            let d = format!("{line} {s}\n{beside_it}");
            let tree = Tree::new(
                "the-pair-is-refused",
                &[
                    LIB,
                    ("src/i.antt", &format!("pub {s} : Type 1\n{s} = Type 0\n")),
                    ("src/D.antt", &d),
                    (file, X),
                ],
            );
            let told = told_with_holes(&tree, &["D"], false);
            let (_, stopped, decls) = (told.iter().find(|(m, ..)| m == "lib.D")).expect("reported");
            let rejected = decls.iter().any(|(_, status)| *status == Status::Rejected);
            match stopped {
                Some(why) => assert!(why.contains("is already a name of this module"), "{d}{why}"),
                None => assert!(rejected, "{d}{decls:?}"),
            }
        }
    }
}

/// One road has one answer. Through `DD`, after `pub use lib.D as DD`, a `use` line of a file below `lib.D` brings what is private to `lib.D`, as it does by
/// `lib.D`'s own path, and as a dotted name of a declaration names it. So one level below and two; under another name; a record and its field; through two rows; alone in
/// the header, and above and below a line that names `lib.D` by its own path. A file that stands elsewhere is refused as ever. From nothing, filling a cache and over it.
#[test]
fn a_use_line_sees_through_a_passed_on_modules_name_what_it_sees_by_the_modules_own_path() {
    const D: &str = "pub mod K\n\nunfoldable p : Type 1\np = Type 0\n\nrecord R : Type 1 where\n  f : Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
    const G: &str = "abbrev pub g : Type 1\ng = ";
    for (n, (header, body, private)) in [
        ("from lib.X.DD use p\n", format!("{G}p\n"), "p"),
        ("from lib.X.DD use p as r\n", format!("{G}r\n"), "p"),
        ("from lib.X.DD use y, p\n", format!("{G}p\n"), "p"),
        ("from lib.Y.EE use p\n", format!("{G}p\n"), "p"),
        (
            "from lib.X.DD use p\nfrom lib.D use p\n",
            format!("{G}p\n"),
            "p",
        ),
        (
            "from lib.D use y\nfrom lib.X.DD use p\n",
            format!("{G}p\n"),
            "p",
        ),
        (
            "from lib.X.DD use R, R.f\n",
            "abbrev pub g : R → Type 0\ng = f\n".to_string(),
            "R",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!("{header}\n{body}");
        let tree = Tree::new(
            &format!("a-use-line-from-below-{n}"),
            &[
                LIB,
                ("src/D.antt", D),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/Y.antt", "pub use lib.X.DD as EE\n"),
                ("src/D/K.antt", &format!("pub mod L\n{text}")),
                ("src/D/K/L.antt", &text),
                ("src/Out.antt", &text),
            ],
        );
        for cache in [false, true, true] {
            assert_eq!(
                refused_in(&tree, &["D.K", "D.K.L"], cache),
                [],
                "{text}cache: {cache}"
            );
        }
        let outside = [false, true, true].map(|cache| {
            let mut told = told_with_holes(&tree, &["Out"], cache).into_iter();
            let out = told.find(|(name, ..)| name == "lib.Out");
            out.and_then(|(_, stopped, _)| stopped).unwrap_or_default()
        });
        assert!(
            outside[0] == outside[1] && outside[0] == outside[2],
            "{text}{outside:?}"
        );
        let path = match header.contains("lib.Y.EE") {
            true => "lib.Y.EE",
            false => "lib.X.DD",
        };
        let begins = format!(
            "module `{path}` has no `{private}` that can be named from here: it is private to `lib.D` and the modules below it"
        );
        assert!(outside[0].starts_with(&begins), "{text}{}", outside[0]);
    }
}

/// What such a line may not do by the module's own path it may not do through the row, and is told in the same words: pass a private name on, and pass on a right to unfold that the module
/// does not give.
#[test]
fn a_use_line_from_below_is_refused_through_a_row_as_by_the_modules_own_path() {
    const D: &str = "pub mod K\n\nabbrev p : Type 1\np = Type 0\n\nq : Type 1\nq = Type 0\n";
    for (n, (marks, name, says)) in [
        (
            "pub",
            "p",
            "`p` is private to `lib.D` and the modules below it, so `pub use` cannot pass it on",
        ),
        (
            "unfoldable",
            "q",
            "`q`: remove `unfoldable` from this line, or mark it `unfoldable` in module `lib.D`",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let said = ["lib.D", "lib.X.DD"].map(|d| {
            let tree = Tree::new(
                &format!("refused-from-below-{n}"),
                &[
                    LIB,
                    ("src/D.antt", D),
                    ("src/X.antt", "pub use lib.D as DD\n"),
                    ("src/D/K.antt", &format!("{marks} from {d} use {name}\n")),
                ],
            );
            let stopped = check_file(&tree, "src/D/K.antt").stopped;
            stopped
                .map(|e| e.message.finding().to_string())
                .unwrap_or_default()
        });
        assert_eq!(said[0], said[1], "{marks}");
        assert!(said[0].starts_with(says), "{}", said[0]);
    }
}

/// The readings settle on a `use` line whose every step is shown by the file's own view alone. `lib.a`, `lib.a.b` and `lib.a.b.c` each bring the next under a private name, and the reader stands
/// below all three. Each reading has one table more at hand, goes one step further, and lists one path more. A reader that stands
/// below the first alone is refused at the second step.
#[test]
fn the_readings_settle_on_a_use_line_through_rows_that_only_the_files_own_view_shows() {
    let reader = "from lib.m.A1.B1.C1 use p\n\nabbrev pub g : Type 1\ng = p\n";
    let tree = Tree::new(
        "a-use-line-through-private-rows",
        &[
            LIB,
            ("src/m.antt", "pub use lib.a as A1\n"),
            ("src/a.antt", "pub mod b\npub mod Side\nuse lib.a.b as B1\n"),
            ("src/a/b.antt", "pub mod c\nuse lib.a.b.c as C1\n"),
            (
                "src/a/b/c.antt",
                "pub mod K\n\nabbrev p : Type 1\np = Type 0\n",
            ),
            ("src/a/b/c/K.antt", reader),
            ("src/a/Side.antt", reader),
        ],
    );
    for cache in [false, true, true] {
        assert_eq!(refused_in(&tree, &["a.b.c.K"], cache), [], "cache: {cache}");
    }
    let side = check_file(&tree, "src/a/Side.antt").stopped;
    let side = side
        .map(|e| e.message.finding().to_string())
        .unwrap_or_default();
    assert!(
        side.starts_with("module `lib.m.A1.B1` has no `C1` that can be named from here"),
        "{side}"
    );
}

/// `lib.D` passes on its own child `Open`, so its table has a row of the child's name. The reading with nothing elaborated and the check read such a line alike: a leaf that
/// nothing uses, a `pub` one, one that a pattern uses, and one that is refused.
#[test]
fn a_use_line_from_below_goes_on_through_a_row_for_the_modules_own_child() {
    const OPEN: &str = "pub data N : Type 0 where\n  z : N\n\nabbrev ho : Type 1\nho = Type 0\n";
    // (the reader; how its refusal begins, if it is refused; the leaves that are called unused)
    for (n, (reader, refused, unused)) in [
        ("from lib.X.DD.Open use z\n", "", vec!["z"]),
        ("pub from lib.X.DD.Open use z\n", "", vec![]),
        (
            "from lib.X.DD.Open use z\n\nabbrev pub f : lib.D.Open.N → lib.D.Open.N\nf z = z\n",
            "",
            vec![],
        ),
        (
            "pub from lib.X.DD.Open use ho\n",
            "module `lib.X.DD.Open` has no `ho` that can be named from here: it is private",
            vec![],
        ),
        // (a child that no row brings: the path goes down by the `mod` line)
        ("from lib.X.DD.Shut use z\n", "", vec!["z"]),
    ]
    .into_iter()
    .enumerate()
    {
        let tree = Tree::new(
            &format!("a-row-for-the-modules-own-child-{n}"),
            &[
                LIB,
                (
                    "src/D.antt",
                    "pub mod K\npub mod Open\npub mod Shut\npub use lib.D.Open\n",
                ),
                ("src/D/Open.antt", OPEN),
                ("src/D/Shut.antt", OPEN),
                ("src/X.antt", "pub use lib.D as DD\n"),
                ("src/D/K.antt", reader),
            ],
        );
        let told = |cache: bool| {
            let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
            antt_terms::with_large_stack(move |stack| {
                let p = crate::project::Project::read(&pf).expect("project file");
                let mut resolve = crate::session::ProjectModules::new(p, 0);
                let opts = CheckOptions {
                    cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
                    ..opts(stack)
                };
                let checked = check_modules(&["D.K".to_string()], &mut resolve, opts)
                    .expect("the session opens");
                let m = checked.module("lib.D.K").expect("reported");
                assert!(m.decls.iter().all(|d| d.errors.is_empty()), "{:?}", m.decls);
                let stopped = m.stopped.as_ref().map(|e| e.message.finding().to_string());
                let unused: Vec<String> =
                    (m.unused.iter().map(|at| at.text(&m.src).to_string())).collect();
                (stopped.unwrap_or_default(), unused)
            })
        };
        let said = [false, true, true].map(told);
        assert!(said[0] == said[1] && said[0] == said[2], "{reader}{said:?}");
        let (stopped, called_unused) = &said[0];
        assert!(
            stopped.starts_with(refused) && stopped.is_empty() == refused.is_empty(),
            "{reader}{stopped}"
        );
        assert_eq!(*called_unused, unused, "{reader}");
