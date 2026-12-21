// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

/// A folder of this test's own, which holds a project file at each of `files`' folders. It goes when dropped.
struct Laid(PathBuf);

impl Laid {
    fn new(test: &str, files: &[(&str, &str)]) -> Laid {
        let dir = std::env::temp_dir().join(format!("antt-one-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (folder, text) in files {
            std::fs::create_dir_all(dir.join(folder).join("src")).unwrap();
            std::fs::write(dir.join(folder).join(PROJECT_FILE), text).unwrap();
        }
        Laid(dir)
    }

    fn read(&self, folder: &str) -> Result<Project, String> {
        Project::read(&self.0.join(folder).join(PROJECT_FILE))
    }
}

impl Drop for Laid {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const BASE: &str = r#"{"name": "base"}"#;

#[test]
fn a_file_is_read_with_all_that_it_mounts() {
    let laid = Laid::new(
        "all",
        &[
            (
                "app",
                r#"{"name": "app", "mounts": {"util": "../util", "base": "../base"},
                    "axioms": ["base.M.f"], "native-extensions": ["nat"]}"#,
            ),
            (
                "util",
                r#"{"name": "util", "src": ".", "mounts": {"base": "../base"}, "axioms": ["util.M.g"]}"#,
            ),
            ("base", BASE),
        ],
    );
    let at = |path: &str| laid.0.join("app").join(path);
    let expected = Project {
        file: at(PROJECT_FILE),
        libraries: vec![
            Library::of_files("app", at("src"), vec![1, 2]),
            Library::of_files("util", at("../util"), vec![2]),
            Library::of_files("base", at("../base/src"), vec![]),
        ],
        native_extensions: vec!["nat".into()],
        axioms: vec!["base.M.f".into()],
        mounts: Vec::new(),
        unread: Vec::new(),
    };
    assert_eq!(laid.read("app"), Ok(expected));
    // a module goes by its own library's file
    let util = Project::locate(&laid.0.join("util/X.antt"))
        .unwrap()
        .unwrap();
    assert_eq!(util.axioms, ["util.M.g"]);
}

#[test]
fn a_path_that_is_not_the_projects_name_is_a_mount() {
    let laid = Laid::new(
        "paths",
        &[
            (
                "c",
                r#"{"name": "c-proofs", "mounts": {"R.c.proofs": ".", "R.c.specs": "../s", "base": "../base", "b": "../base"}}"#,
            ),
            (
                "s",
                r#"{"name": "c-specs", "mounts": {"R.c.specs": ".", "c-specs": "../base"}}"#,
            ),
            ("base", BASE),
        ],
    );
    let read = laid.read("c").unwrap();
    let deps: Vec<&[usize]> = read.libraries.iter().map(|l| &l.deps[..]).collect();
    assert_eq!(deps, [&[1, 2][..], &[2], &[]]);
    let mounts: Vec<_> = (read.mounts.iter().map(|it| (it.by, it.library, &*it.at))).collect();
    let expected = [
        (0, 0, "R.c.proofs"),
        (0, 1, "R.c.specs"),
        (0, 2, "base"),
        (0, 2, "b"),
        (1, 1, "R.c.specs"),
        (1, 2, "c-specs"),
    ];
    assert_eq!(mounts, expected);
}

#[test]
fn a_mod_line_is_answered_by_a_mount() {
    let app = r#"{"name": "app", "mounts": {"app.Net.Y": "../base"}}"#;
    let laid = Laid::new("child", &[("app", app), ("base", BASE)]);
    for (file, text) in [
        ("app/src/Lib.antt", "mod Net\n"),
        ("app/src/Net.antt", "mod Y\n\nabbrev t : Type 1\nt = Y.t\n"),
        ("base/src/Lib.antt", "abbrev pub t : Type 1\nt = Type 0\n"),
    ] {
        std::fs::write(laid.0.join(file), text).unwrap();
    }
    let project = laid.read("app").unwrap();
    antt_terms::with_large_stack(move |stack| {
        let opts = crate::session::CheckOptions::on(stack);
        let checked = crate::session::check_library(&project, 0, opts);
        assert!(checked.expect("listed").accepted());
    });
}

#[test]
fn a_child_further_down_may_be_called_prim() {
    let app = r#"{"name": "app", "mounts": {"app.Net.Prim": "../base"}}"#;
    let laid = Laid::new("deeper", &[("app", app), ("base", BASE)]);
    assert!(laid.read("app").is_ok());
}

#[test]
fn a_project_that_is_reached_by_two_ways_is_one_project() {
    let laid = Laid::new(
        "twice",
        &[
            (
                "app",
                r#"{"name": "app", "mounts": {"l": "../l", "r": "../r"}}"#,
            ),
            ("l", r#"{"name": "l", "mounts": {"base": "../base"}}"#),
            ("r", r#"{"name": "r", "mounts": {"base": "../link"}}"#),
            ("base", BASE),
        ],
    );
    std::os::unix::fs::symlink(laid.0.join("base"), laid.0.join("link")).unwrap();
    let read = laid.read("app").unwrap();
    assert_eq!(read.libraries.len(), 4);
    assert_eq!(read.libraries[1].deps, read.libraries[2].deps);
}

/// As in a build's sandbox, where each file is a link that leads out and the folders are the sandbox's own.
#[test]
fn mounts_are_followed_from_where_a_linked_file_stands() {
    let app = r#"{"name": "app", "mounts": {"base": "../base"}}"#;
    let laid = Laid::new("sandbox", &[("out/app", app), ("out/base", BASE)]);
    for folder in ["app", "base"] {
        let [real, link] = ["out", "in"].map(|side| laid.0.join(side).join(folder));
        std::fs::create_dir_all(link.join("src")).unwrap();
        std::os::unix::fs::symlink(real.join(PROJECT_FILE), link.join(PROJECT_FILE)).unwrap();
    }
    let read = laid.read("in/app").unwrap();
    let src = read.libraries[1].src().map(resolved);
    assert_eq!(src, Some(resolved(&laid.0.join("in/base/src"))));
}

/// Links lead to a folder whose real path is too long for the system to give. As it is written, the path leads to another project.
#[test]
fn a_folder_with_no_real_path_is_refused() {
    use std::os::unix::fs::symlink;
    let files = [("app", BASE), ("q", r#"{"name": "q"}"#)];
    let laid = Laid::new("long", &files);
    let (long, mut at) = ("d".repeat(250), laid.0.join("app/l"));
    symlink(".", &at).unwrap();
    for _ in 0..20 {
