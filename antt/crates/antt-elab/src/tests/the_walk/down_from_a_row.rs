// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Down from a module that another passes on, where the file could not write the lower module's own path: its library does not declare that module's, or a module above it is private.
//! On a `use` line as in a term. A library's declared dependencies bound the first name of a path, and nothing else.

use super::*;

const APP: (&str, &str) = (
    "antt-project.json",
    r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
);
const FACADE: (&str, &str) = (
    "facade/antt-project.json",
    r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
);
const DEEP: (&str, &str) = ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#);
const OTHER_X: &str = "abbrev pub x : Type 1\nx = Type 0 → Type 0\n";

/// `app` declares `facade` alone. `facade.m` passes on `deep.p`, and `facade.Hid.K`, which stands below a private module. `reader` is the text of `app.R`.
fn three_libraries(tag: &str, reader: &str) -> Tree {
    Tree::new(
        tag,
        &[
            APP,
            FACADE,
            DEEP,
            ("deep/p.antt", "pub mod B\nmod Shut\n"),
            ("deep/p/B.antt", &format!("pub mod C\n\n{X}")),
            ("deep/p/B/C.antt", X),
            ("deep/p/Shut.antt", X),
            ("deep/q.antt", "pub mod B\n"),
            ("deep/q/B.antt", OTHER_X),
            ("facade/Lib.antt", "pub mod m\nmod Hid\n"),
            ("facade/Hid.antt", "pub mod K\n"),
            ("facade/Hid/K.antt", "pub mod B\n"),
            ("facade/Hid/K/B.antt", X),
            (
                "facade/m.antt",
                "pub use deep.p as PP\npub use facade.Hid.K\npub use deep as All\n",
            ),
            ("app/R.antt", reader),
        ],
    )
}

/// Each way in which a reader names the `x` of the module to which `path` leads from `facade.m`: its header, and the name.
fn ways_to(path: &str) -> Vec<String> {
    let (row, below) = path.split_once('.').expect("a row, and a way down");
    let last = path.rsplit('.').next().expect("a name");
    [
        (format!("from facade.m.{path} use x\n"), "x".to_string()),
        (format!("from facade.m.{row} use {below}.x\n"), "x".into()),
        (format!("use facade.m.{path}\n"), format!("{last}.x")),
        (format!("use facade.m.{path} as Z\n"), "Z.x".into()),
        (
            format!("use facade.m.{row} as Q\nfrom Q.{below} use x\n"),
            "x".into(),
        ),
        (
            format!("from Q.{below} use x\nuse facade.m.{row} as Q\n"),
            "x".into(),
        ),
        (
            format!("use facade.m as M\nfrom M.{path} use x as y\n"),
            "y".into(),
        ),
        (format!("use facade.m.{row} as Q\n"), format!("Q.{below}.x")),
        ("use facade.m as M\n".into(), format!("M.{path}.x")),
        (String::new(), format!("facade.m.{path}.x")),
        (String::new(), format!("package.facade.m.{path}.x")),
    ]
    .map(|(header, name)| format!("{header}\nabbrev pub t : Type 1\nt = {name}\n"))
    .to_vec()
}

/// What a check of `app.R` says of it: what stopped it, or why `t` is refused, or what `t` means. `cache`: over the tree's cache, where the meaning is not asked.
fn said_of_the_reader(tree: &Tree, cache: bool) -> String {
    let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    antt_terms::with_large_stack(move |stack| {
        let p = crate::project::Project::read(&pf).expect("project file");
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let opts = CheckOptions {
            cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
            ..opts(stack)
        };
        let checked =
            check_modules(&["R".to_string()], &mut resolve, opts).expect("the session opens");
        let m = checked.module("app.R").expect("reported");
        let refused = (m.decls.iter().flat_map(|d| &d.errors)).map(|e| e.message.finding());
        match (&m.stopped, refused.collect::<Vec<_>>().join("; ")) {
            (Some(stopped), _) => stopped.message.finding(),
            (None, refused) if !refused.is_empty() => refused,
            _ if checked.accepted() => "accepted".to_string(),
            _ => "something below is refused".to_string(),
        }
    })
}

/// [`said_of_the_reader`] over the cache as it lies, from nothing, and over the cache again: the three agree.
fn said_warm_and_cold(tree: &Tree, what: &str) -> String {
    let said = [true, false, true].map(|cache| said_of_the_reader(tree, cache));
    assert!(said[0] == said[1] && said[0] == said[2], "{what}: {said:?}");
    said[0].clone()
}

fn t_means(tree: &Tree) -> String {
    let path = tree.path("app/R.antt");
    antt_terms::with_large_stack(move |stack| {
        let src = std::fs::read_to_string(&path).unwrap();
        let file = crate::session::check_path(&path, &src, opts(stack));
        assert!(file.accepted(), "{:?} {:?}", file.stopped, file.decls);
        file.normal_form("t").expect("it is admitted")
    })
}

/// By every way of writing it: a child and a grandchild of a module of a library that is not declared, a child of a module below a private one, and down from a library's root.
#[test]
fn a_path_goes_down_from_a_row_where_the_file_cannot_write_the_modules_own_path() {
    for (path, module) in [
        ("PP.B", "deep.p.B"),
        ("PP.B.C", "deep.p.B.C"),
        ("K.B", "facade.Hid.K.B"),
        ("All.p.B", "deep.p.B"),
    ] {
        for reader in ways_to(path) {
            let tree = three_libraries("down-from-a-row", &reader);
            assert_eq!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            assert_eq!(t_means(&tree), "Type 0", "{reader}");
            // (it needs the module that has the row, and the lowest on the way down)
            assert_eq!(
                header_lines(&tree, "app.R", &["imports-written"]),
                [format!(
                    "imports-written facade.m facade.m.{path}..{module}"
                )],
                "{reader}"
            );
            let (_, modules) = roots_checked(&tree, &["R"], true);
            assert!(modules.iter().all(|(_, kept)| *kept), "{reader}{modules:?}");
        }
    }
}

/// A child whose `mod` line is not `pub` stays shut, and the refusal says so.
#[test]
fn a_private_child_behind_a_row_is_refused_by_every_way() {
    for path in ["PP.Shut", "All.p.Shut"] {
        for reader in ways_to(path) {
            let tree = three_libraries("shut-behind-a-row", &reader);
            let said = said_warm_and_cold(&tree, &reader);
            assert!(
                said.contains("it wants `pub mod Shut` in `deep.p`"),
                "{reader}{said}"
            );
        }
    }
}

/// The module's own path stays refused, in the same words whether or not the file has had the module fetched through the row.
#[test]
fn the_modules_own_path_is_refused_whatever_was_fetched_through_a_row() {
    for (path, own) in [("PP.B", "deep.p.B"), ("K.B", "facade.Hid.K.B")] {
        for (line, name) in [
            (format!("from {own} use x as own\n"), "own".to_string()),
            (format!("from package.{own} use x as own\n"), "own".into()),
            (format!("use {own} as Own\n"), "Own.x".into()),
            (String::new(), format!("{own}.x")),
            (String::new(), format!("package.{own}.x")),
        ] {
            let by_its_own_path = format!("\nabbrev pub u : Type 1\nu = {name}\n");
            let alone = format!("{line}{by_its_own_path}");
            let alone = said_warm_and_cold(&three_libraries("own-path", &alone), &alone);
            assert_ne!(alone, "accepted", "{line}{name}");
            for beside in ways_to(path) {
                let reader = format!("{line}{beside}{by_its_own_path}");
                let tree = three_libraries("own-path", &reader);
                assert_eq!(said_warm_and_cold(&tree, &reader), alone, "{reader}");
            }
        }
    }
}

/// A check over a cache says what a check from nothing says after each edit that moves where the path leads.
#[test]
fn a_path_down_from_a_row_is_read_alike_over_a_cache_and_from_nothing_after_edits() {
    for reader in ways_to("PP.B") {
        let tree = three_libraries("edits-down-from-a-row", &reader);
        let after = |file: &str, text: &str| {
            std::fs::write(tree.path(file), text).unwrap();
            said_warm_and_cold(&tree, &format!("{reader}{file}: {text}"))
        };
        let needs = || header_lines(&tree, "app.R", &["imports-written"]);
        assert_eq!(said_warm_and_cold(&tree, &reader), "accepted");
        // the row denotes another module
        assert_eq!(after("facade/m.antt", "pub use deep.q as PP\n"), "accepted");
        assert_eq!(
            needs(),
            ["imports-written facade.m facade.m.PP.B..deep.q.B"],
            "{reader}"
        );
        assert_eq!(t_means(&tree), "Type 0 → Type 0", "{reader}");
        // the child is private; its line is gone; the row is private; the row is gone; the child is refused
        for (file, broken, mended) in [
            ("deep/q.antt", "mod B\n", "pub mod B\n"),
            ("deep/q.antt", "", "pub mod B\n"),
            (
                "facade/m.antt",
                "use deep.q as PP\n",
                "pub use deep.q as PP\n",
            ),
            ("facade/m.antt", "", "pub use deep.q as PP\n"),
            ("deep/q/B.antt", "pub x : Type 1\nx = x\n", OTHER_X),
            ("deep/q/B.antt", "use deep.Gone\n", OTHER_X),
        ] {
            assert_ne!(after(file, broken), "accepted", "{reader}{file}: {broken}");
            assert_eq!(after(file, mended), "accepted", "{reader}{file}: {mended}");
        }
        // the row comes by another row, and by a glob
        after("facade/Hid/K.antt", "pub mod B\npub use deep.p as PP\n");
        assert_eq!(
