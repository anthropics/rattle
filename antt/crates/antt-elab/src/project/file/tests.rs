
















                    "axioms": ["base.M.f"], "native-extensions": ["nat"]}"#,
                "",
                "a",
                "app",
                "app",
                "c",
                "s",
                "util",
                r#"{"name": "a", "x": [{"k": 1}, {"k": 2}], "mounts": {"b": "../b"}}"#,
                r#"{"name": "all", "mounts": {"a": "a", "base": "base"}}"#,
                r#"{"name": "app", "mounts": {"l": "../l", "r": "../r"}}"#,
                r#"{"name": "app", "mounts": {"util": "../util", "base": "../base"},
                r#"{"name": "c-proofs", "mounts": {"R.c.proofs": ".", "R.c.specs": "../s", "base": "../base", "b": "../base"}}"#,
                r#"{"name": "c-specs", "mounts": {"R.c.specs": ".", "c-specs": "../base"}}"#,
                r#"{"name": "util", "src": ".", "mounts": {"base": "../base"}, "axioms": ["util.M.g"]}"#,
            "built-in modules",
            "cannot read its antt-project.json",
            "form a cycle: a → back → a",
            "later/antt-project.json: this library is written in edition \"2\"",
            "names its library \"base\" too",
            "over",
            "stands there under its own name",
            "the key \"base\" stands twice",
            "the same or nested source roots",
            "whole names of axioms",
            "would be checked under that one",
            (
            (
            (
            (
            (
            (
            (
            ("a", r#"{"name": "a"}"#),
            ("b", r#"{"name": "b", "mount": {"a": "../a"}}"#),
            ("base", BASE),
            ("base", BASE),
            ("base", BASE),
            ("base", BASE),
            ("l", r#"{"name": "l", "mounts": {"base": "../base"}}"#),
            ("r", r#"{"name": "r", "mounts": {"base": "../link"}}"#),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            far
            format!(r#"{{"q": {far}}}"#)
            Library::of_files("app", at("src"), vec![1, 2]),
            Library::of_files("base", at("../base/src"), vec![]),
            Library::of_files("util", at("../util"), vec![2]),
            mounts(r#"{"a": "../base"}"#),
            mounts(r#"{"back": "../back"}"#),
            mounts(r#"{"base": "../base", "b": "../twin"}"#),
            mounts(r#"{"base": "../base", "base": "../twin"}"#),
            mounts(r#"{"in": "src/in"}"#),
            mounts(r#"{"over": "../over"}"#),
            mounts(r#"{"R.a": ".", "R.a.Prim.x": "../base"}"#),
            mounts(r#"{"x": "../none"}"#),
            r#"{"name": "a", "axioms": 1}"#.into(),
            r#"{"name": "a", "src": "../base/src"}"#.into(),
            r#"{"name": "over", "mounts": {"later": "../later"}}"#,
            std::fs::create_dir_all(dir.join(folder).join("src")).unwrap();
            std::fs::write(dir.join(folder).join(PROJECT_FILE), text).unwrap();
        "add \"base\", with its folder, to \"mounts\" in {}",
        "all",
        "edition",
        "hint",
        "paths",
        "src/../".repeat(300)
        "twice",
        "unread",
        &[
        &[
        &[
        &[
        &[
        &[("a", named), ("b", r#"{"name": "b", "edition": "1"}"#)],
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
        (
        ("a/src/in", r#"{"name": "in", "src": "."}"#),
        ("all", r#"{"libraries": [{"name": "a", "src": "src"}]}"#),
        ("app/src/Lib.antt", "mod Net\n"),
        ("app/src/Net.antt", "mod Y\n\nabbrev t : Type 1\nt = Y.t\n"),
        ("back", r#"{"name": "back", "mounts": {"a": "../a"}}"#),
        ("base", BASE),
        ("base/src/Lib.antt", "abbrev pub t : Type 1\nt = Type 0\n"),
        ("later", r#"{"name": "later", "edition": "2"}"#),
        ("twin", BASE),
        ("{}".into(), "expected one library"),
        (0, 0, "R.c.proofs"),
        (0, 1, "R.c.specs"),
        (0, 2, "b"),
        (0, 2, "base"),
        (1, 1, "R.c.specs"),
        (1, 2, "c-specs"),
        (mounts(r#"["../base"]"#), "an object such as"),
        (mounts(r#"{"a.Prim": "../base"}"#), "built-in modules"),
        (mounts(r#"{"all": "../all"}"#), "expected one library"),
        (mounts(r#"{"base": 1}"#), "a folder's path"),
        (mounts(r#"{"Prim.x": "../base"}"#), "built-in modules"),
        (mounts(r#"{"x..y": "../base"}"#), "has an empty segment"),
        (r#"{"edition": "2"}"#.into(), "reads only edition \"1\""),
        (r#"{"name": "a", "edition": 1}"#.into(), "a string, as in"),
        (r#"{"name": "a", "name": "b"}"#.into(), "stands twice"),
        (r#"{"name": "a.b"}"#.into(), "no name for a library"),
        (r#"{"name": "Prim"}"#.into(), "no name for a library"),
        (r#"{"name": 1}"#.into(), "expected one library"),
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
        .unwrap()
        .unwrap();
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(checked.expect("listed").accepted());
        assert!(checked.is_ok_and(|it| !it.session.accepted()));
        assert!(said.contains(words), "{text}: {said}");
        assert!(why.contains("too long"), "{why}");
        at.push("n");
        axioms: vec!["base.M.f".into()],
        file.display()
        file: at(PROJECT_FILE),
        for (folder, text) in files {
        Laid(dir)
        let [real, link] = ["out", "in"].map(|side| laid.0.join(side).join(folder));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let checked = crate::session::check_library(&project, 0, opts);
        let checked = crate::session::check_project(&by_hand, &[0], opts);
        let dir = std::env::temp_dir().join(format!("antt-one-{test}-{}", std::process::id()));
        let far = format!(r#""l{}/../../q""#, "/n".repeat(20));
        let far = if key == "src" {
        let files: Vec<_> = others.into_iter().chain([("a", &*text)]).collect();
        let opts = crate::session::CheckOptions::on(stack);
        let opts = crate::session::CheckOptions::on(stack);
        let said = Laid::new("refused", &files).read("a").unwrap_err();
        let text = format!(r#"{{"name": "app", "{key}": {far}}}"#);
        let why = Project::parse(&laid.0.join("app").join(PROJECT_FILE), &text).unwrap_err();
        libraries: vec![
        library: 1,
        mounts: Vec::new(),
        name: "base.M".into(),
        native_extensions: vec!["nat".into()],
        Project::read(&self.0.join(folder).join(PROJECT_FILE))
        r#"{{"name": "app", "src": "{}src"}}"#,
        std::fs::create_dir(at.join(&long)).unwrap();
        std::fs::create_dir_all(at.join("../../q")).unwrap();
        std::fs::create_dir_all(link.join("src")).unwrap();
        std::fs::write(laid.0.join(file), text).unwrap();
        std::os::unix::fs::symlink(real.join(PROJECT_FILE), link.join(PROJECT_FILE)).unwrap();
        symlink(&long, at.join("n")).unwrap();
        unread: Vec::new(),
        }
        } else {
        };
    );
    );
    );
    );
    );
    );
    );
    );
    // (a host that names such a root itself has its modules checked)
    // (a mount that is not there is not found by how it reads)
    // (and a file there is of no project)
    // (nor may the way to a folder be padded till looks below it fail)
    // a module goes by its own library's file
    ] {
    ] {
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(hint.contains(&words), "{hint}");
    assert!(laid.read("app").is_ok());
    assert!(Project::locate(&file).is_err());
    assert!(Project::parse(&laid.0.join("app").join(PROJECT_FILE), &padded).is_err());
    assert!(Project::parse(&laid.0.join("app").join(PROJECT_FILE), text).is_err());
    assert!(Project::parse(&laid.0.join("none").join(PROJECT_FILE), itself).is_ok());
    assert_eq!(deps, [&[1, 2][..], &[2], &[]]);
    assert_eq!(laid.read("a").unwrap().unread, unread);
    assert_eq!(laid.read("a").unwrap().unread_note(), None);
    assert_eq!(laid.read("app"), Ok(expected));
    assert_eq!(mounts, expected);
    assert_eq!(read.libraries.len(), 4);
    assert_eq!(read.libraries[1].deps, read.libraries[2].deps);
    assert_eq!(src, Some(resolved(&laid.0.join("in/base/src"))));
    assert_eq!(util.axioms, ["util.M.g"]);
    by_hand.libraries[0] = Library::of_files("base", at.join("r"), Vec::new());
    fn drop(&mut self) {
    fn new(test: &str, files: &[(&str, &str)]) -> Laid {
    fn read(&self, folder: &str) -> Result<Project, String> {
    for (file, text) in [
    for (text, words) in [
    for _ in 0..20 {
    for folder in ["app", "base"] {
    for key in ["src", "mounts"] {
    let (long, mut at) = ("d".repeat(250), laid.0.join("app/l"));
    let app = r#"{"name": "app", "mounts": {"app.Net.Prim": "../base"}}"#;
    let app = r#"{"name": "app", "mounts": {"app.Net.Y": "../base"}}"#;
    let app = r#"{"name": "app", "mounts": {"base": "../base"}}"#;
    let at = |path: &str| laid.0.join("app").join(path);
    let deps: Vec<&[usize]> = read.libraries.iter().map(|l| &l.deps[..]).collect();
    let expected = [
    let expected = Project {
    let file = at.join("X.antt");
    let file = resolved(&laid.0.join("a")).join(PROJECT_FILE);
    let files = [("app", BASE), ("q", r#"{"name": "q"}"#)];
    let hint = laid.read("").unwrap().undeclared_hint(&wanted).unwrap();
    let itself = r#"{"name": "a", "mounts": {"b.a": "."}}"#;
    let laid = Laid::new(
    let laid = Laid::new(
    let laid = Laid::new(
    let laid = Laid::new(
    let laid = Laid::new(
    let laid = Laid::new(
    let laid = Laid::new("child", &[("app", app), ("base", BASE)]);
    let laid = Laid::new("deeper", &[("app", app), ("base", BASE)]);
    let laid = Laid::new("long", &files);
    let laid = Laid::new("sandbox", &[("out/app", app), ("out/base", BASE)]);
    let mounts = |these: &str| format!(r#"{{"name": "a", "mounts": {these}}}"#);
    let mounts: Vec<_> = (read.mounts.iter().map(|it| (it.by, it.library, &*it.at))).collect();
    let mut by_hand = laid.read("app").unwrap();
    let named = r#"{"name": "a", "edition": "1", "mounts": {"b": "../b"}}"#;
    let others = [
    let padded = format!(
    let project = laid.read("app").unwrap();
    let read = laid.read("app").unwrap();
    let read = laid.read("c").unwrap();
    let read = laid.read("in/app").unwrap();
    let src = read.libraries[1].src().map(resolved);
    let text = r#"{"name": "app", "mounts": {"q": "../q", "r": "none/../../q"}}"#;
    let unread = [(None, "x".into()), (Some("b".into()), "mount".into())];
    let util = Project::locate(&laid.0.join("util/X.antt"))
    let wanted = crate::project::ModuleRef {
    let words = format!(
    std::fs::create_dir(at.join("r")).unwrap();
    std::fs::remove_file(&file).unwrap();
    std::fs::write(&file, "").unwrap();
    std::fs::write(at.join("r/Lib.antt"), "x : ⊥\nx = tt\n").unwrap();
    std::os::unix::fs::symlink(laid.0.join("base"), laid.0.join("link")).unwrap();
    symlink(".", &at).unwrap();
    use std::os::unix::fs::symlink;
    }
    }
    }
    }
    }
    }
    }
    }
    });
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A folder of this test's own, which holds a project file at each of `files`' folders. It goes when dropped.
/// As in a build's sandbox, where each file is a link that leads out and the folders are the sandbox's own.
/// Links lead to a folder whose real path is too long for the system to give. As it is written, the path leads to another project.
const BASE: &str = r#"{"name": "base"}"#;
fn a_child_further_down_may_be_called_prim() {
fn a_file_is_read_with_all_that_it_mounts() {
fn a_folder_with_no_real_path_is_refused() {
fn a_mod_line_is_answered_by_a_mount() {
fn a_path_that_is_not_the_projects_name_is_a_mount() {
fn a_project_that_is_reached_by_two_ways_is_one_project() {
fn mounts_are_followed_from_where_a_linked_file_stands() {
fn the_first_edition_may_be_named() {
fn the_hint_for_a_project_that_is_not_mounted_names_the_importers_file() {
fn unread_keys_are_collected_from_every_file() {
fn what_is_refused() {
impl Drop for Laid {
impl Laid {
struct Laid(PathBuf);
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
