




















                    "antt-project.json",
                    "facade/m.antt",
                    "imports-written facade.m facade.m.{path}..{module}"
                    "pub use deep.p as Y\npub from deep.T use Y, c\n",
                    r#"{"name": "app", "src": "app", "mounts": {"lib": "src"}}"#,
                "facade/m.antt",
                "facade/m.antt",
                "pub use deep.p as PP\npub use facade.Hid.K\npub use deep as All\n",
                "pub use deep.q as PP\n",
                "use deep.q as PP\n",
                "{reader}"
                "{reader}{said}"
                (
                (
                ("app/R.antt", &reader),
                ("app/R.antt", reader),
                ("deep/p.antt", "pub mod c\n"),
                ("deep/p/c.antt", X),
                ("deep/T.antt", "pub data Y : Type 0 where\n  c : Y\n"),
                ("src/antt-project.json", r#"{"name": "lib", "src": "."}"#),
                ("src/p.antt", "pub mod B\n"),
                ("src/p/B.antt", X),
                ("src/S.antt", header),
                ("src/S/C.antt", "pub use lib.p as PP\n"),
                ),
                ),
                )],
                [format!(
                APP,
                assert_eq!(said_warm_and_cold(&tree, &reader), alone, "{reader}");
                DEEP,
                FACADE,
                header_lines(&tree, "app.R", &["imports-written"]),
                let reader = format!("{line}{beside}{by_its_own_path}");
                let tree = three_libraries("own-path", &reader);
                said.contains("it wants `pub mod Shut` in `deep.p`"),
            "a-covered-row",
            "a-member-and-a-child",
            "accepted"
            "c",
            "c",
            "facade.m.Y",
            "from facade.m.Y use c\nfrom facade.m.Y.c use x\n",
            "Type 1",
            "use facade.m.Y\nfrom facade.m use Y\n",
            "use facade.m.Y\nfrom facade.m use Y\nfrom Y use c\n",
            "x".into(),
            "x".into(),
            "Y",
            "y".into(),
            "Y.c.x",
            "{reader}"
            "{reader}"
            &[
            &[
            (
            (
            ("app/R.antt", reader),
            ("deep/p.antt", "pub mod B\nmod Shut\n"),
            ("deep/p/B.antt", &format!("pub mod C\n\n{X}")),
            ("deep/p/B/C.antt", X),
            ("deep/p/Shut.antt", X),
            ("deep/q.antt", "", "pub mod B\n"),
            ("deep/q.antt", "mod B\n", "pub mod B\n"),
            ("deep/q.antt", "pub mod B\n"),
            ("deep/q/B.antt", "pub x : Type 1\nx = x\n", OTHER_X),
            ("deep/q/B.antt", "use deep.Gone\n", OTHER_X),
            ("deep/q/B.antt", OTHER_X),
            ("facade/Hid.antt", "pub mod K\n"),
            ("facade/Hid/K.antt", "pub mod B\n"),
            ("facade/Hid/K/B.antt", X),
            ("facade/Lib.antt", "pub mod m\nmod Hid\n"),
            ("facade/m.antt", "", "pub use deep.q as PP\n"),
            ("src/A.antt", "mod Hid\npub use Hid.K\n"),
            ("src/A/Hid.antt", "pub mod K\n"),
            ("src/A/Hid/K.antt", "pub mod B\n"),
            ("src/A/Hid/K/B.antt", X),
            ("src/Lib.antt", root),
            ("src/Z.antt", "from lib.A.K.B use *\n"),
            (format!("from package.{own} use x as own\n"), "own".into()),
            (format!("from {own} use x as own\n"), "own".to_string()),
            (format!("use {own} as Own\n"), "Own.x".into()),
            (None, refused) if !refused.is_empty() => refused,
            (Some(stopped), _) => stopped.message.finding(),
            (String::new(), format!("package.{own}.x")),
            (String::new(), format!("{own}.x")),
            ),
            ),
            );
            );
            ..opts(stack)
            // (it needs the module that has the row, and the lowest on the way down)
            ["imports-written facade.m facade.m.PP.B..deep.q.B"],
            ["imports-written facade.m facade.m.PP.B..deep.q.B"],
            ],
            ],
            _ => "something below is refused".to_string(),
            _ if checked.accepted() => "accepted".to_string(),
            after("facade/m.antt", "pub use facade.Hid.K.PP\n"),
            APP,
            assert!(
            assert!(modules.iter().all(|(_, kept)| *kept), "{reader}{modules:?}");
            assert_eq!(
            assert_eq!(after(file, mended), "accepted", "{reader}{file}: {mended}");
            assert_eq!(fetched, open, "{reader}{text}");
            assert_eq!(said == "accepted", open, "{reader}{text}{said}");
            assert_eq!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            assert_eq!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            assert_eq!(t_means(&tree), "Type 0", "{reader}");
            assert_ne!(after(file, broken), "accepted", "{reader}{file}: {broken}");
            assert_ne!(alone, "accepted", "{line}{name}");
            assert_ne!(said_warm_and_cold(&tree, &reader), "accepted", "{reader}");
            cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
            check_modules(&["R".to_string()], &mut resolve, opts).expect("the session opens");
            DEEP,
            FACADE,
            for beside in ways_to(path) {
            format!("from Q.{below} use x\nuse facade.m.{row} as Q\n"),
            format!("use facade.m as M\nfrom M.{path} use x as y\n"),
            format!("use facade.m.{row} as Q\nfrom Q.{below} use x\n"),
            format!("{SAID}\n(to paste this, add: {line})")
            goal(format!("h : {path}.T\nh = Type 0\n")),
            let (_, modules) = roots_checked(&tree, &["R"], false);
            let (_, modules) = roots_checked(&tree, &["R"], true);
            let alone = format!("{line}{by_its_own_path}");
            let alone = said_warm_and_cold(&three_libraries("own-path", &alone), &alone);
            let by_its_own_path = format!("\nabbrev pub u : Type 1\nu = {name}\n");
            let checked = check_file(&tree, "app/R.antt");
            let fetched = modules.iter().any(|(module, _)| module == "lib.p.B");
            let reader = format!("{line}{beside}\nabbrev pub u : Type 1\nu = {name}\n");
            let refused = checked.decls.iter().flat_map(|d| &d.errors);
            let said = said_warm_and_cold(&tree, &reader);
            let said = said_warm_and_cold(&tree, reader);
            let tree = three_libraries("a-dependency-goes", &reader);
            let tree = three_libraries("down-from-a-row", &reader);
            let tree = three_libraries("shut-behind-a-row", &reader);
            LIB,
            needs(),
            needs(),
            refused.map(|e| e.words().into_owned()).collect::<String>()
            said_warm_and_cold(&tree, &format!("{reader}{file}: {text}"))
            std::fs::write(tree.path("app/R.antt"), reader).unwrap();
            std::fs::write(tree.path("src/S.antt"), text).unwrap();
            std::fs::write(tree.path(APP.0), &with_deep).unwrap();
            std::fs::write(tree.path(APP.0), APP.1).unwrap();
            std::fs::write(tree.path(file), text).unwrap();
            true,
            true,
            true,
            }
        "abbrev pub t : Type 1\nt = app.S.BB.C.x\n",
        "abbrev pub t : Type 1\nt = lib.S.PP.B.x\n",
        "from app.S.BB use x\n\nabbrev pub t : Type 1\nt = x\n",
        "from app.S.BB.C use x\n\nabbrev pub t : Type 1\nt = x\n",
        "from lib.S.PP.B use x\n\nabbrev pub t : Type 1\nt = x\n",
        &[
        (
        (
        (
        (
        (
        (
        ("", "facade.m.Y", "facade.m.Y.c", true),
        ("", "Type 1", "facade.m.Y.c.x", true),
        ("All.p.B", "deep.p.B"),
        ("deep.p.B", "facade.m.PP.B"),
        ("deep.p.B.C", "facade.m.PP.B.C"),
        ("facade.Hid.K.B", "facade.m.K.B"),
        ("from facade.m use PP.B as Z\n", "`use facade.m.PP.B as Z`"),
        ("from facade.m.PP use B\n", "Write `use facade.m.PP.B`"),
        ("from facade.m.PP use Shut\n", "it wants `pub mod Shut`"),
        ("from facade.m.PP.B use C\n", "Write `use facade.m.PP.B.C`"),
        ("from facade.m.Y use c\n", "facade.m.Y", "c", true),
        ("from facade.m.Y.c use x\n", "Type 1", "x", true),
        ("K.B", "facade.Hid.K.B"),
        ("PP.B", "deep.p.B"),
        ("PP.B.C", "deep.p.B.C"),
        ("use facade.m as M\n".into(), format!("M.{path}.x")),
        ("use facade.m.Y.c\n", "Type 1", "c.x", true),
        ("use facade.m.Y\nfrom facade.m use Y\n", "Y", "Y.c", true),
        (format!("from facade.m.{path} use x\n"), "x".to_string()),
        (format!("from facade.m.{row} use {below}.x\n"), "x".into()),
        (format!("use facade.m.{path} as Z\n"), "Z.x".into()),
        (format!("use facade.m.{path}\n"), format!("{last}.x")),
        (format!("use facade.m.{row} as Q\n"), format!("Q.{below}.x")),
        (String::new(), format!("facade.m.{path}.x")),
        (String::new(), format!("package.facade.m.{path}.x")),
        ),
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
        // the child is private; its line is gone; the row is private; the row is gone; the child is refused
        // the row comes by another row, and by a glob
        // the row denotes another module
        [
        ]
        ] {
        ] {
        ],
        after("facade/Hid/K.antt", "pub mod B\npub use deep.p as PP\n");
        after("facade/Hid/K.antt", "pub mod B\npub use deep.q as PP\n");
        assert!(file.accepted() && file.unused.len() == 1, "{line}");
        assert!(file.accepted(), "{:?} {:?}", file.stopped, file.decls);
        assert!(said.contains(words), "{line}{said}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(after("facade/m.antt", "pub use deep.q as PP\n"), "accepted");
        assert_eq!(goal(format!("{line}\n\nh : T\nh = Type 0\n")), SAID);
        assert_eq!(said == "accepted", admitted, "{reader}{said}");
        assert_eq!(said_warm_and_cold(&tree, &reader), "accepted");
        assert_eq!(said_warm_and_cold(&tree, reader), "accepted", "{reader}");
        assert_eq!(t_means(&tree), "Type 0 → Type 0", "{reader}");
        assert_eq!(t_means(&tree), "Type 0 → Type 0", "{reader}");
        assert_eq!(t_means(&tree), "Type 0", "{reader}");
        const SAID: &str = "expected type `T`, but this has type `Type 1`";
        file.normal_form("t").expect("it is admitted")
        for (file, broken, mended) in [
        for (line, name) in [
        for (text, open) in [(header, true), (&*covered, false), (header, true)] {
        for beside in ways_to("PP.B") {
        for reader in ways_to(path) {
        for reader in ways_to(path) {
        let after = |file: &str, text: &str| {
        let checked =
        let covered = format!("{header}\nabbrev pub PP : Type 1\nPP = Type 0\n");
        let file = check_file(&three_libraries("unused-below-a-row", line), "app/R.antt");
        let file = crate::session::check_path(&path, &src, opts(stack));
        let file = format!("{}.antt", module.replace('.', "/"));
        let goal = |reader: String| {
        let header = "pub mod C\npub from lib.S.C use *\n";
        let line = format!("from {path} use T");
        let m = checked.module("app.R").expect("reported");
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let needs = || header_lines(&tree, "app.R", &["imports-written"]);
        let opts = CheckOptions {
        let p = crate::project::Project::read(&pf).expect("project file");
        let reader = format!("{header}\nabbrev pub t : {ty}\nt = {name}\n");
        let refused = (m.decls.iter().flat_map(|d| &d.errors)).map(|e| e.message.finding());
        let said = said_of_the_reader(&three_libraries("a-child-in-braces", line), false);
        let said = said_warm_and_cold(&tree, &reader);
        let src = std::fs::read_to_string(&path).unwrap();
        let text = std::fs::read_to_string(tree.path(&file)).unwrap();
        let tree = three_libraries("edits-down-from-a-row", &reader);
        let tree = three_libraries("passed-on-again", reader);
        let tree = three_libraries("printed-down-from-a-row", "");
        let tree = Tree::new(
        let tree = Tree::new(
        let with_a_type = format!("{text}\npub data T : Type 0 where\n  t : T\n");
        match (&m.stopped, refused.collect::<Vec<_>>().join("; ")) {
        std::fs::write(tree.path("app/Lib.antt"), "pub mod R\npub mod S\n").unwrap();
        std::fs::write(tree.path("app/S.antt"), "pub use facade.m.PP.B as BB\n").unwrap();
        std::fs::write(tree.path(&file), with_a_type).unwrap();
        tag,
        }
        }
        }
        }
        }
        }
        }
        };
        };
        };
    "antt-project.json",
    "facade/antt-project.json",
    )
    .map(|(header, name)| format!("{header}\nabbrev pub t : Type 1\nt = {name}\n"))
    .to_vec()
    [
    ]
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(file.accepted(), "{:?} {:?}", file.stopped, file.decls);
    assert!(said.contains("cycle"), "{said}");
    assert!(said.contains("does not stand below"), "{said}");
    assert!(said[0] == said[1] && said[0] == said[2], "{what}: {said:?}");
    for (header, ty, name, admitted) in [
    for (line, name) in [("from deep.p.B use x as own\n", "own"), ("", "deep.p.B.x")] {
    for (line, words) in [
    for (module, path) in [
    for (path, module) in [
    for (path, own) in [("PP.B", "deep.p.B"), ("K.B", "facade.Hid.K.B")] {
    for line in ["from facade.m.PP.B use x\n", "use facade.m.PP.B\n"] {
    for path in ["PP.Shut", "All.p.Shut"] {
    for reader in [
    for reader in [
    for reader in ways_to("PP.B") {
    let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    let (row, below) = path.split_once('.').expect("a row, and a way down");
    let child = "from lib.R use base\n\nabbrev pub x : Type 1\nx = base\n";
    let file = check_file(&tree, "src/Lib.antt");
    let files = |root: &'static str| {
    let last = path.rsplit('.').next().expect("a name");
    let path = tree.path("app/R.antt");
    let reader = "from lib.m.PP.B use x\n\nabbrev pub base : Type 1\nbase = x\n";
    let root = "mod A\nmod Z\nfrom A.K.B use *\n\nabbrev pub t : Type 1\nt = x\n";
    let said = [true, false, true].map(|cache| said_of_the_reader(tree, cache));
    let said = stopped.map(|e| e.message.finding()).unwrap_or_default();
    let said = stopped.map(|e| e.message.finding()).unwrap_or_default();
    let stopped = check_file(&tree, "src/R.antt").stopped;
    let stopped = check_file(&tree, "src/Z.antt").stopped;
    let tree = passed_on_with_a_child("a-cycle-down-from-a-row", child, reader);
    let tree = Tree::new("a-glob-down-from-a-row", &files(root));
    let with_deep = APP.1.replace("}}", r#", "deep": "deep"}}"#);
    r#"{"name": "app", "src": "app", "mounts": {"facade": "facade"}}"#,
    r#"{"name": "facade", "src": ".", "mounts": {"deep": "../deep"}}"#,
    said[0].clone()
    Tree::new(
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
    })
    })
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
#[test]
);
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Down from a module that another passes on, where the file could not write the lower module's own path: its library does not declare that module's, or a module above it is private.
//! On a `use` line as in a term. A library's declared dependencies bound the first name of a path, and nothing else.
/// [`said_of_the_reader`] over the cache as it lies, from nothing, and over the cache again: the three agree.
/// `app` declares `facade` alone. `facade.m` passes on `deep.p`, and `facade.Hid.K`, which stands below a private module. `reader` is the text of `app.R`.
/// A check over a cache says what a check from nothing says after each edit that moves where the path leads.
/// A child whose `mod` line is not `pub` stays shut, and the refusal says so.
/// A child's name in a list is told what the direct path is told: that it is a module, or why the file may not name it.
/// A file names the module by its own path too, while its library declares the module's. Once that is no longer declared the file is refused, over a cache as from nothing, though the row still has
/// A glob's path goes down from a row too, and still has to end below the file's own module.
/// A line that nothing uses is warned of, like any other.
/// A line whose way down ends at a module that needs the reader closes a cycle, and is told so.
/// An item and a module that is passed on share the name `Y`; the item has a member `c`, and the module a child `c`. `Y.c` is the member, as it was, in a term and in a list. A longer path goes to
/// By every way of writing it: a child and a grandchild of a module of a library that is not declared, a child of a module below a private one, and down from a library's root.
/// Each way in which a reader names the `x` of the module to which `path` leads from `facade.m`: its header, and the name.
/// row. So no way leads to `lib.p.B`, and it is not fetched. Once the declaration is gone the way is open.
/// the child. So does a line with no list, which names a module.
/// The loader reads headers, and a header does not show what a module declares. `lib.S` has a glob over a module that passes `lib.p` on as `PP`, and declares a `PP` of its own, which covers that
/// the module fetched.
/// The module's own path stays refused, in the same words whether or not the file has had the module fetched through the row.
/// What a check of `app.R` says of it: what stopped it, or why `t` is refused, or what `t` means. `cache`: over the tree's cache, where the meaning is not asked.
/// What a goal shows of an item below a module that is passed on is its name, under a `use` line with the path down from the row, and reads back. Below a private child no path leads.
/// What a line takes down from a row it may pass on in turn, and from that row the way leads further down.
const APP: (&str, &str) = (
const DEEP: (&str, &str) = ("deep/antt-project.json", r#"{"name": "deep", "src": "."}"#);
const FACADE: (&str, &str) = (
const OTHER_X: &str = "abbrev pub x : Type 1\nx = Type 0 → Type 0\n";
fn a_child_behind_a_row_is_passed_on() {
fn a_childs_name_in_braces_behind_a_row_is_told_of_the_module() {
fn a_dependency_that_goes_is_missed_though_a_row_still_leads_to_the_module() {
fn a_glob_goes_down_from_a_row() {
fn a_globs_row_that_a_declaration_covers_leads_nowhere() {
fn a_goal_writes_an_item_by_the_way_down_from_a_row() {
fn a_line_down_from_a_row_that_closes_a_cycle_is_refused() {
fn a_member_comes_before_a_child_behind_a_row_of_the_items_name() {
fn a_path_down_from_a_row_is_read_alike_over_a_cache_and_from_nothing_after_edits() {
fn a_path_goes_down_from_a_row_where_the_file_cannot_write_the_modules_own_path() {
fn a_private_child_behind_a_row_is_refused_by_every_way() {
fn an_unused_line_down_from_a_row_is_warned_of() {
fn said_of_the_reader(tree: &Tree, cache: bool) -> String {
fn said_warm_and_cold(tree: &Tree, what: &str) -> String {
fn t_means(tree: &Tree) -> String {
fn the_modules_own_path_is_refused_whatever_was_fetched_through_a_row() {
fn three_libraries(tag: &str, reader: &str) -> Tree {
fn ways_to(path: &str) -> Vec<String> {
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
}
