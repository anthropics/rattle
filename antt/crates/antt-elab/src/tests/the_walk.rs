













                "pub mod K\n\nunfoldable p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n",
                "src/D.antt",
                (m.name.clone(), stopped, decls.collect())
                .collect()
                let decls = m.decls.iter().map(|d| (d.name.clone(), d.status));
                let stopped = m.stopped.as_ref().map(|e| e.message.finding().to_string());
            (
            ("src/D/K.antt", text),
            ("src/m.antt", "pub use lib.p as PP\n"),
            ("src/Out.antt", text),
            ("src/p.antt", "pub mod B\n"),
            ("src/p/B.antt", child),
            ("src/R.antt", reader),
            ("src/X.antt", "pub use lib.D as DD\n"),
            ),
            ..opts(stack)
            ..opts(stack)
            .collect();
            .expect("the session opens");
            .map(|m| {
            all.filter(|(name, _)| name.starts_with(&format!("lib.{root}.")))
            allow_holes: true,
            cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
            cache: cache.then_some(crate::session::Cache { dir, threads: 0 }),
            let all = refused_in(&tree, &[root], cache).into_iter();
            LIB,
            LIB,
            })
        &[
        &[
        ],
        ],
        assert!(m.stopped.is_none(), "{:?}", m.stopped);
        assert!(said[0] == said[1] && said[0] == said[2], "{text}{said:?}");
        files.push((reader, &text));
        format!("use lib.p.B as Other\n{text}\nabbrev pub other : Type 1\nother = Other.{x}\n"),
        format!("{text}\nabbrev pub other : Type 1\nother = lib.p.B.{x}\n"),
        let checked = check_modules(&roots, &mut resolve, opts).expect("the session opens");
        let checked = check_modules(std::slice::from_ref(&root), &mut resolve, opts)
        let m = checked.module(&format!("lib.{root}")).expect("reported");
        let mut files = files.to_vec();
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let mut resolve = crate::session::ProjectModules::new(p, 0);
        let mut told: Vec<_> = (checked.modules.iter())
        let of_the_reader = |cache: bool| -> Vec<(String, String)> {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let p = crate::project::Project::read(&pf).expect("project file");
        let p = crate::project::Project::read(&pf).expect("project file");
        let said = [false, true, true].map(of_the_reader);
        let t = m.decls.iter().find(|d| d.name == "t").expect("declared");
        let tree = Tree::new(tag, &files);
        said[0].clone()
        t.errors[0].message.to_string()
        tag,
        tag,
        text.to_string(),
        told
        told.sort_by(|a: &(String, _, _), b| a.0.cmp(&b.0));
        };
        };
        };
    ("", "lib.D"),
    ("", "lib.m.PP"),
    ("", "lib.X.DD"),
    ("use lib.D as Q\n\n", "Q"),
    ("use lib.m as M\n\n", "M.PP"),
    ("use lib.m.PP as Q2\n\n", "Q2"),
    ("use lib.X.DD as Q\n\n", "Q"),
    (reader, root): (&str, &str),
    )
    )
    [
    ]
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(said[0], said[1], "{text}");
    files: &[(&str, &str)],
    let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    let (pf, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    let root = root.to_string();
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    let said = [text.to_string(), with_a_mention].map(|text| {
    let with_a_mention = format!("{text}\nabbrev pub other : Type 1\nother = lib.D.y\n");
    said[0].clone()
    tag: &str,
    text: &str,
    Tree, check_file, header_lines, opts, refused_in, roots_checked, run_as, told_of,
    Tree::new(
    Tree::new(
    })
    })
    });
) -> Vec<(String, String)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! it, does not hang on what else the file names. So through a module that another passes on, at the first name, and where the module reached is the file's own.
//! The tests stand in the files of `the_walk/`, by what they hold; what they share stands here.
//! The walk down a dotted name (`crate::scope`, `scope/means.rs`): each step asks the tree of `mod` lines first. What a name means, and what is said of
/// `text`, which does not name `lib.p.B` by that module's own path, three times: as it is; with a `use` line for that module, and a use of it; and with a declaration that names it
/// by its whole path. `x`: a `pub` name of that module.
/// for the module.
/// How a reader comes to the module that is passed on: its header, and how it then writes that module.
/// How a reader writes `lib.D`, which `lib.X` passes on as `DD`: its header, and what it then writes. By the module's own path, through the row, behind a qualifier for the row and behind one
/// not.
/// The modules `roots` of `tree`'s one library checked in one session under `--allow-holes`: each module that is reported, sorted.
/// the table of `lib.D` is at hand from the first: the two say the same, in the same words. So do a check from nothing, one that fills a cache and one over it.
/// The texts of a known fault: `lib.D` has a private `p`, and `lib.X` passes `lib.D` on as `DD`. `text` is the text of `lib.D.K`, which stands below `lib.D`, and of `lib.Out`, which does
/// The texts of a known fault: `lib.m` passes `lib.p` on as `PP`, and `lib.p` has a child `B`, whose text is `child`. `reader` is the text of `lib.R`.
/// What [`told_with_holes`] tells of a module: its name, the words of what stopped it, and each of its declarations with its status.
/// What is refused in a reader of the project `files`, which stands at `from` and whose text is `text`. It is checked alone, and beside a declaration that names `lib.D` by its own path, so that
/// Where a reader of `lib.D` stands: its file, and its name under `lib`. Below `lib.D`, and beside it.
/// Why `t` of the module `lib.{root}` of `tree` is refused: the words of its first error. Other modules may have been stopped.
];
];
const BELOW_D: (&str, &str) = ("src/D/K.antt", "D.K");
const BESIDE_D: (&str, &str) = ("src/Z.antt", "Z");
const D_AS_WRITTEN: [(&str, &str); 4] = [
const LIB: (&str, &str) = ("antt-project.json", r#"{"name":"lib"}"#);
const THROUGH_A_ROW: [(&str, &str); 3] = [
const X: &str = "abbrev pub x : Type 1\nx = Type 0\n";
const Y: &str = "abbrev pub y : Type 1\ny = Type 0\n";
fn a_private_name_behind_a_row(tag: &str, text: &str) -> Tree {
fn beside_other_mentions(text: &str, x: &str) -> [String; 3] {
fn passed_on_with_a_child(tag: &str, child: &str, reader: &str) -> Tree {
fn said_alone_and_beside_a_mention_of_d(
fn told_with_holes(tree: &Tree, roots: &[&str], cache: bool) -> Vec<ToldOfAModule> {
fn why_t_is_refused(tree: &Tree, root: &str, cache: bool) -> String {
mod a_child_and_an_item;
mod a_definition_beside_a_child;
mod behind_a_row;
mod down_from_a_row;
mod from_below;
mod one_road;
mod over_a_cache;
mod the_ends_of_a_path;
type ToldOfAModule = (String, Option<String>, Vec<(String, Status)>);
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Status, check_modules};
use super::modules::{
}
}
}
}
}
}
};
