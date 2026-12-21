








                    ("src/D.antt", &d),
                    ("src/X.antt", "pub use lib.D as DD\n"),
                    ("src/Z.antt", &reader),
                    amiss.push(format!("{d_written}.{item}.f, {what}: {said:?}"));
                    LIB,
                  pub v : Q.AA.R2\nv = Q.AA.R2.g\n";
                "abbrev pub a1 : Type 1\na1 = lib.D.r_s.f lib.D.rv\n",
                "antt-project.json",
                "app/R.antt",
                "facade/antt-project.json",
                "from lib.X.DD use p\n\nabbrev pub g : Type 1\ng = p\n",
                "from lib.X.DD use y\n\nabbrev pub g : Type 1\ng = y\n",
                "internal error: this file was not checked, because antt could not settle which modules it needs"
                "pub mod K\nuse lib.D.K\n\nabbrev pub t : Type 1\nt = K.x\n",
                "pub use lib.A as AA\n\npub data R : Type 0 where\n  f : R\n",
                "src/A.antt",
                "src/D.antt",
                "src/D.antt",
                "src/D/K.antt",
                "src/D/KY.antt",
                "src/Z1.antt",
                "src/Z4.antt",
                "use facade.m.PP as Q2\n\npub w : Q2.r_s\nw = Q2.r_s.f\n",
                "use lib.D as Q\n\nabbrev pub a1 : Type 1\na1 = Q.r_s.f Q.rv\n",
                &[
                &format!("a-child-comes-{n}-{k}"),
                &format!("{X}\npub data R2 : Type 0 where\n  g : R2\n"),
                ],
                all.filter(|(name, _)| name.starts_with("lib.Z.")).collect()
                if said[0] != said[1] || said[0] != said[2] || said[1].len() != refused {
                let all = refused_in(&tree, &["Z"], cache).into_iter();
                let said = [true, false, true].map(of_the_reader);
                r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
                r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
                }
            "abbrev p : Type 2\np = Type 1\n",
            "abbrev pub p : Type 1\np = Type 0\n",
            "abbrev q : Type 1\nq = Type 0\n",
            "another spelling",
            "another type",
            "back, and pub",
            "{over_the_cache:?}"
            "{said}"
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
            ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#),
            ("deep/p.antt", p),
            ("facade/m.antt", "pub use deep.p as PP\n"),
            ("src/A.antt", "abbrev pub a : Type 1\na = Type 0\n"),
            ("src/App.antt", "abbrev pub t : Type 1\nt = lib.A.a\n"),
            ("src/D.antt", &d("abbrev p : Type 1\np = Type 0\n")),
            ("src/D.antt", d),
            ("src/D/K.antt", X),
            ("src/Other.antt", "abbrev pub o : Type 1\no = Type 0\n"),
            ("src/X.antt", "pub use lib.D as DD\n"),
            ("src/Z.antt", reader),
            (false, 0),
            (false, 1),
            (true, 0),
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
            ),
            );
            .filter(|(_, status)| *status != Status::Admitted);
            .find_map(|(_, stopped, _)| stopped)
            .into_iter()
            amiss.push(format!("{what}: {said:?}"));
            both("as laid", 0);
            both("the child has come", 1);
            both("the child has gone", 0);
            check_modules(&roots, &mut resolve, opts(stack)).expect("the session opens")
            crate::session::check_path(&file, &src, opts(stack))
            let d = format!("pub data {item} : Type 0 where\n  f : {item}\n\n{Y}");
            let mut both = |what: &str, refused: usize| {
            let of_the_reader = |cache: bool| -> Vec<(String, String)> {
            let reader = format!("{header}pub t : {d_written}.{item}\nt = {d_written}.{item}.f\n");
            let tree = Tree::new(
            LIB,
            LIB,
            LIB,
            LIB,
            LIB,
            over_the_cache.iter().any(|(name, _)| name == reader),
            said.starts_with(
            std::fs::create_dir_all(tree.path("src/D")).unwrap();
            std::fs::remove_file(tree.path(file)).unwrap();
            std::fs::write(tree.path("src/D.antt"), &d).unwrap();
            std::fs::write(tree.path("src/D.antt"), format!("pub mod {item}\n\n{d}")).unwrap();
            std::fs::write(tree.path(file), "abbrev pub f : Type 1\nf = Type 0\n").unwrap();
            };
            };
        "a-child-comes-in-a-library-that-is-not-declared",
        "a-child-that-a-line-brings",
        "a-private-child-comes",
        "a-use-line-from-below-over-a-cache",
        "no-child-no-listing",
        "readings-that-waver",
        "{over_the_cache:?}"
        &[
        &[
        &[
        &[
        &[
        &[
        (
        (
        (
        ("gone", "", (true, 0)),
        ("src/D.antt", "pub f : Nope\nf = Type 0\n"),
        ("src/X.antt", "pub from lib.D use f\n"),
        ("src/Z.antt", "pub u : Type 1\nu = lib.X.f\n"),
        (stopped.is_some(), refused.count())
        ),
        ),
        ),
        );
        );
        .enumerate()
        .into_iter()
        ["imports-written lib.D", "paths "]
        ["imports-written lib.X lib.D"]
        ["imports-written lib.X lib.D"]
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(
        assert!(
        assert!(c.module("lib.Other").expect("reported").accepted());
        assert_eq!(e.kind, EK::Internal);
        at: crate::session::FaultAt::NamesAloneWavers,
        both(what, expected);
        declaration: String::new(),
        for (k, (header, d_written)) in D_AS_WRITTEN.into_iter().enumerate() {
        header_lines(&tree, "lib.D.K", &["imports-written"]),
        header_lines(&tree, "lib.D.KY", &["imports-written"]),
        header_lines(&tree, "lib.Z", &["imports-written", "paths"]),
        if said.iter().any(|said| *said != expected) {
        let (_, stopped, decls) = k.expect("reported");
        let c = crate::session::with_planted_fault(wavers(), || {
        let c = crate::session::with_planted_fault(wavers(), || {
        let e = stopped.expect("stopped");
        let k = told.find(|(name, ..)| name == "lib.D.K");
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let mut told = told_with_holes(&tree, &["D.K", "D.KY"], cache).into_iter();
        let p = crate::project::Project::read(&pf).expect("project file");
        let refused = decls
        let roots = ["App".to_string(), "Other".to_string()];
        let said = [true, false, true].map(of_k);
        let said = e.message.finding();
        let src = std::fs::read_to_string(&file).unwrap();
        let told = told_with_holes(&tree, &["X"], cache).into_iter();
        LIB,
        over_the_cache.iter().any(|(name, _)| name == "app.R.w"),
        std::fs::write(tree.path("src/D.antt"), d(p)).unwrap();
        told(c.module("lib.App").expect("reported").stopped.as_ref());
        told(c.stopped.as_ref());
        told.filter(|(module, ..)| module == "lib.X")
        }
        }
        });
        });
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
    // (a child that a line of the module's own header brings under its name is at hand with the header: a name of two names behind it asks for nothing)
    // (each place where a check over the cache and one from nothing differ, or where either says something else than is expected)
    // (of `lib.D.K`: what stopped it, and its declarations that were not admitted)
    // a `pub` child, in a library that the reader's does not declare
    // a private child
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(warm.is_some() && warm == cold, "{warm:?} {cold:?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(amiss, [""; 0]);
    assert_eq!(amiss, [""; 0]);
    assert_eq!(header_lines(&tree, "lib.D", &["paths"]), ["paths "]);
    assert_eq!(over_the_cache, refused_in(&tree, &["R"], false));
    assert_eq!(over_the_cache, refused_in(&tree, &["Z1", "Z4"], false));
    assert_eq!(refused_in(&tree, &["D"], true), []);
    assert_eq!(refused_in(&tree, &["R"], true), []);
    assert_eq!(refused_in(&tree, &["Z"], true), []);
    assert_eq!(refused_in(&tree, &["Z"], true).len(), 2);
    assert_eq!(refused_in(&tree, &["Z1", "Z4"], true), []);
    assert_eq!(said[0], said[1]);
    both("as laid", (false, 0));
    for (n, (item, file)) in [("R", "src/D/R.antt"), ("a_b", "src/D/a_b.antt")]
    for (what, p, expected) in [
    for reader in ["lib.Z1.a1", "lib.Z4.a1"] {
    let (pf, file) = (tree.path("antt-project.json"), tree.path("src/App.antt"));
    let (warm, cold) = (stopped(true), stopped(false));
    let _ = told_with_holes(&tree, &["X"], true);
    let child = "abbrev pub f : Type 1\nf = Type 0\n";
    let d = "pub data R : Type 0 where\n  f : R\n  f : R\n";
    let d = "pub record r_s : Type 2 where\n  pub f : Type 1\n\nabbrev pub rv : r_s\nrv = record { f = Type 0 }\n";
    let d = |p: &str| format!("pub mod K\npub mod KY\n\n{p}\nabbrev pub y : Type 1\ny = Type 0\n");
    let data = "pub data T : Nope where\n  f : T\n";
    let files = [
    let files = [LIB, ("src/D.antt", d), ("src/X.antt", x)];
    let mut amiss: Vec<String> = Vec::new();
    let mut amiss: Vec<String> = Vec::new();
    let mut both = |what: &str, expected: (bool, usize)| {
    let of_k = |cache: bool| {
    let over_the_cache = refused_in(&tree, &["R"], true);
    let over_the_cache = refused_in(&tree, &["Z1", "Z4"], true);
    let p = "pub data r_s : Type 0 where\n  f : r_s\n";
    let reader = "use lib.D as Q\n\npub s : Type 0\ns = Q.R\n\npub t : Q.R\nt = Q.R.f\n\nabbrev pub u : Type 1\nu = Q.AA.x\n\n\
    let said = [true, false].map(|cache| refused_in(&tree, &["Z"], cache));
    let stopped = |cache| {
    let told = |stopped: Option<&crate::elab::error::ElabError>| {
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new("a-child-bars-a-line", &files);
    let tree = Tree::new("a-refused-row-changes", &files);
    let wavers = || crate::session::Fault {
    let x = "pub from lib.D use R, R.f\n";
    std::fs::create_dir_all(tree.path("deep/p")).unwrap();
    std::fs::create_dir_all(tree.path("src/D")).unwrap();
    std::fs::create_dir_all(tree.path("src/D")).unwrap();
    std::fs::write(tree.path("deep/p.antt"), format!("pub mod r_s\n\n{p}")).unwrap();
    std::fs::write(tree.path("deep/p/r_s.antt"), child).unwrap();
    std::fs::write(tree.path("src/D.antt"), data).unwrap();
    std::fs::write(tree.path("src/D.antt"), format!("mod R\n\n{d}")).unwrap();
    std::fs::write(tree.path("src/D.antt"), format!("mod r_s\n\n{d}")).unwrap();
    std::fs::write(tree.path("src/D/R.antt"), "").unwrap();
    std::fs::write(tree.path("src/D/r_s.antt"), child).unwrap();
    {
    }
    }
    }
    });
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a checked file lists of the walk, edits over a cache, and readings that do not settle.
/// A `use` line that brings a private name through a row, from below, is held to that name over a cache. The row's module is an import of the file that no line of its header
/// A check over a cache says what a check from nothing says when a child comes to a module beside an item of its spelling, under a reader that is kept. Until then the reader's name was the
/// A private child comes beside a data type that was refused already, so the table stays as it was. A `use` line that went on behind the type's name is barred now.
/// A refused definition turns into a constructor of a refused type, under a module that passes the name on: that module is read anew. (Its checked file was taken, and failed to load.)
/// A step at which the tree has no child lists nothing: an item's member, `Q.R.f`, a name through a row, `Q.AA.x`, and an item's member behind the row, `Q.AA.R2.g`. The row's module is not
/// fault is planted: a reading forgets a path once a module has been fetched for it, so an edge comes and goes. So for a library's module and for the file that is checked by name.
/// imported for it. (The reader here stands beside that module. One that is the module, or stands below it, asks for it.) That the module has no such child need not be held by a listed path: its table can have nothing spelled like a child, so what the reader
/// item's member; from then on the step is the child's, and the item's declaration is refused for the clash, with a plain spelling and with an escape: so the module's
/// nothing says. (A reader below the module that brings a `pub` name by the same road lists the module too: which names it may see there goes by where it stands.)
/// or after. The item's declaration is refused for the clash, so the table moves.
/// records of the table holds it ([`a_child_that_comes_beside_an_item_of_its_spelling_is_seen_over_a_cache`]).
/// Should a module's readings not settle, the module is told so, as a fault of antt's, and the run goes on: the other modules keep their verdicts. (It was a panic, which ended the run.) The
/// So too where the reader may not name the child that comes: a private one, and a `pub` one in a library that the reader's own library does not declare. No path of the reader's leads there, before
/// table moves, and the reader is held to what it read there. Then the child goes again.
/// writes. The name gets another type, another spelling, goes, and comes back `pub`: each time a check over the cache says what a check from
fn a_child_that_comes_beside_an_item_of_its_spelling_is_seen_over_a_cache() {
fn a_kept_reader_is_read_anew_when_a_child_comes_that_it_may_not_name() {
fn a_module_whose_readings_do_not_settle_is_told_so_and_the_run_goes_on() {
fn a_refused_row_that_changes_its_kind_is_seen_over_a_cache() {
fn a_step_at_which_the_tree_has_no_child_lists_nothing() {
fn a_use_line_from_below_is_held_to_the_private_name_that_it_brings_through_a_row() {
fn a_use_line_that_a_new_child_bars_is_seen_over_a_cache() {
use super::*;
}
}
}
}
}
}
}
