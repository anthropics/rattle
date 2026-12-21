// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt says to write is read where it is pasted, under the rule for how a path begins: a `use` line that a refusal advises, the path that the refusal
//! of a module at the top names, and what a note or a refusal prints. Through the built binary, over a project of two libraries: `c`, which depends on `store`, and `store`.
//! (The rule itself: tests/cli_how_a_path_begins.rs.)

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const TOP: (&str, &str) = ("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");

/// The project in a fresh folder, with the files `files` beside `store`'s own: each a path below the project's folder, and its text.
fn project_of(tag: &str, files: &[(&str, &str)]) -> PathBuf {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-says-to-write-{tag}-{}",
            common::unique()
        ));
    let own = [
        (
            "antt-project.json",
            r#"{"name": "c", "src": "c/src", "mounts": {"store": "store"}}"#,
        ),
        ("store/antt-project.json", r#"{"name": "store"}"#),
        ("store/src/Lib.antt", "pub mod X\n"),
        ("store/src/X.antt", "pub data S : Type 0 where\n  s : S\n"),
    ];
    for (file, text) in own.iter().chain(files) {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }
    root
}

/// `antt ARGS PATH` in `root`: the exit code, and all that was printed.
fn antt_at(root: &Path, args: &[&str], path: &str) -> (Option<i32>, String) {
    let o = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-says-to-write")
        .args(args)
        .arg(root.join(path))
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

/// `antt ARGS c/src/U.antt`.
fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
    antt_at(root, args, "c/src/U.antt")
}

/// `antt check --no-cache` of the library `c`.
fn check_c(root: &Path) -> (Option<i32>, String) {
    antt_at(root, &["check", "--no-cache"], "c/src")
}

/// A `use` line that a refusal advises reads as it is meant where it is pasted: whole, and behind `package.` exactly where the file's own scope covers its first name. Each kind of
/// cover, and the control with none.
#[test]
fn a_line_that_a_refusal_advises_is_read_where_it_is_pasted() {
    for (what, header, below, line) in [
        ("nothing", "from c.Top use T\n", "", "from c.Top use t"),
        (
            "a declaration",
            "from package.c.Top use T\n",
            "\nc : T → T\nc y = y\n",
            "from package.c.Top use t",
        ),
        (
            "a constructor",
            "from package.c.Top use T\n",
            "\ndata D : Type 0 where\n  c : D\n",
            "from package.c.Top use t",
        ),
        (
            "a name that a line brings",
            "from package.c.Top use T\nuse store.X as c\n",
            "",
            "from package.c.Top use t",
        ),
        (
            "a child",
            "mod c\nfrom package.c.Top use T\n",
            "",
            "from package.c.Top use t",
        ),
        (
            "a name that a glob brings",
            "mod kid\nfrom package.c.Top use T\nfrom kid use *\n",
            "",
            "from package.c.Top use t",
        ),
    ] {
        let told = |more: &str| {
            let text = format!("{header}{more}\nx : T\nx = t\n{below}");
            let root = project_of(
                "advice",
                &[
                    ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                    TOP,
                    ("c/src/U.antt", &text[..]),
                    ("c/src/U/c.antt", ""),
                    (
                        "c/src/U/kid.antt",
                        "pub data c : Type 0 where\n  only : c\n",
                    ),
                ],
            );
            let told = antt(&root, &["check", "--no-cache"]);
            let _ = std::fs::remove_dir_all(&root);
            told
        };
        let (code, said) = told("");
        assert_eq!(code, Some(1), "{what}: {said}");
        assert!(said.contains(&format!("add `{line}`")), "{what}: {said}");
        // (the list that is there is named by its path as the file writes it)
        let path = line.trim_start_matches("from ").trim_end_matches(" use t");
        assert!(
            said.contains(&format!("to a list of names from `{path}` that is there")),
            "{what}: {said}"
        );
        let (code, said) = told(&format!("{line}\n"));
        assert_eq!(code, Some(0), "{what}: {said}");
    }
    // (whole also where a line of the file names the module short)
    let told = |more: &str| {
        let pa = format!("pub mod kid\n\nfrom kid use K\n{more}\nx : K\nx = k\n");
        let root = project_of(
            "advice-child",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/pa.antt", &pa[..]),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ],
        );
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = told("");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("add `from c.pa.kid use k`"), "{said}");
    assert!(
        said.contains("to a list of names from `kid` that is there"),
        "{said}"
    );
    let (code, said) = told("from c.pa.kid use k\n");
    assert_eq!(code, Some(0), "{said}");
}

/// The refusal of a module at the top says how the module is written from the file: behind `package.` where the file's own scope covers the library's name. Pasted without the
/// word, the path would be refused there, or mean another module: under `mod c`, `c.Top` is `c.U.c.Top`.
#[test]
fn what_the_refusal_of_a_top_module_says_to_write_is_read_where_it_is_pasted() {
    for (what, header, below, path) in [
        ("nothing", "", "", "c.Top"),
        ("a child", "mod c\n", "", "package.c.Top"),
        (
            "a name that a line brings",
            "use store.X as c\n",
            "",
            "package.c.Top",
        ),
        ("a declaration", "", "\nc : T\nc = t\n", "package.c.Top"),
    ] {
        let told = |path: &str| {
            let text = format!("{header}from {path} use T, t\n\nx : T\nx = t\n{below}");
            let root = project_of(
                "top-pasted",
                &[
                    ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                    TOP,
                    ("c/src/U.antt", &text[..]),
                    // (another `Top`, with other names)
                    ("c/src/U/c.antt", "pub mod Top\n"),
                    ("c/src/U/c/Top.antt", ""),
                ],
            );
            let told = antt(&root, &["check", "--no-cache"]);
            let _ = std::fs::remove_dir_all(&root);
            told
        };
        let (code, said) = told("Top");
        assert_eq!(code, Some(1), "{what}: {said}");
        assert!(
            said.contains(&format!("From here it is `{path}`")),
            "{what}: {said}"
        );
        let (code, said) = told(path);
        assert_eq!(code, Some(0), "{what}: {said}");
    }
}

/// Where a variable hides a child, the note says how what it hides is written: by the child's whole path behind `package.`. Pasted, that is read.
#[test]
fn what_a_variable_hides_of_a_child_is_written_by_the_childs_whole_path() {
    let with = |body: &str| {
        let pa = format!("pub mod kid\n\nf : kid.K → kid.K\nf kid = {body}\n");
        let root = project_of(
            "hidden-child",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/pa.antt", &pa[..]),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ],
        );
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = with("kid.k");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is written `package.c.pa.kid.k`"), "{said}");
    let (code, said) = with("package.c.pa.kid.k");
    assert_eq!(code, Some(0), "{said}");
}

/// An `open` line takes the name of a child module or of an import above it too, and what the refusal says to write is admitted.
#[test]
fn a_childs_or_an_imports_name_above_an_open_line() {
    let told = |brings: &str, uses: &str, name: &str| {
        let text = format!(
            "pub mod Top\n{brings}\n\nrecord R : Type 1 where\n  a : Type 0\n\nabbrev r : R\nr = record {{ a = Unit {{0}} }}\n\nabbrev x : Type 0\nx = {uses}\n\nopen r use a as {name}\n"
        );
        let root = project_of("above-open", &[("c/src/Lib.antt", &text[..]), TOP]);
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = told("", "Top.T", "Top");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is written `package.c.Top.T`"), "{said}");
    assert_eq!(told("", "package.c.Top.T", "Top").0, Some(0));
    let (code, said) = told("from store.X use S", "S", "S");
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("write `S as …` on that line in place of `S`"),
        "{said}"
    );
    assert_eq!(told("from store.X use S as S2", "S2", "S").0, Some(0));
}

/// A tactic of the prelude hides a library of its name, as any name of the prelude does. A goal writes the library's names behind `package.`, and the bare path is told so.
#[test]
fn a_goal_keeps_clear_of_a_tactic_that_hides_a_library() {
    const A: &str = "pub data N : Type 0 where\n  z : N\n\npub y : N\ny = z\n\npub data E (a : N) : Type 0 where\n  r : E a\n\npub l : E y\nl = r\n";
    for library in ["search", "V"] {
        let uses = format!(
            "from {library}.A use N, E, l\n\na : N → N\na y = let h = l in ?\n\nb : N\nb = {library}.A.y\n"
        );
        let project = format!(r#"{{"name": "{library}", "src": "c/src"}}"#);
        let files = [
            ("antt-project.json", &project[..]),
            ("c/src/Lib.antt", "mod A\nmod U\n"),
            ("c/src/A.antt", A),
            ("c/src/U.antt", &uses[..]),
        ];
        let root = project_of("tactic", &files);
        let (_, said) = antt(&root, &["check", "--no-cache"]);
        let _ = std::fs::remove_dir_all(&root);
        let whole = format!("package.{library}.A.y");
        assert!(said.contains(&format!("h ≔ l : E {whole}")), "{said}");
        assert!(said.contains(&format!("is written `{whole}`")), "{said}");
    }
}

/// `antt type` and `antt nf` write such a library's names as a goal does. A library that nothing hides has its names with no word before them.
#[test]
fn a_type_and_a_normal_form_keep_clear_of_a_tactic_that_hides_a_library() {
    const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N\n\npub y : N\ny = z\n\npub data E (a : N) : Type 0 where\n  r : E a\n\npub l : E y\nl = r\n";
    for (library, before) in [("search", "package."), ("V", "package."), ("plain", "")] {
        let whole = format!("package.{library}.A.y");
        let uses = format!(
            "from {library}.A use N, E, l\n\nk : E {whole}\nk = l\n\nabbrev n : N\nn = {whole}\n"
        );
        let project = format!(r#"{{"name": "{library}", "src": "c/src"}}"#);
        let files = [
            ("antt-project.json", &project[..]),
            ("c/src/Lib.antt", "mod A\nmod U\n"),
            ("c/src/A.antt", A),
            ("c/src/U.antt", &uses[..]),
        ];
        let root = project_of("tactic-type", &files);
        let asked = |command: &str, name: &str| {
            let o = Command::new(common::antt_program())
                .args([command, "--no-cache"])
                .arg(root.join("c/src/U.antt"))
                .arg(name)
                .output()
                .expect("antt runs");
            String::from_utf8_lossy(&o.stdout).trim().to_string()
        };
        let (ty, nf) = (asked("type", "k"), asked("nf", "n"));
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(ty, format!("E {before}{library}.A.y"));
        assert_eq!(nf, format!("{before}{library}.A.z"));
    }
}

/// The line under a goal follows what a module of the header passes on, a native name too, over a cache as in a fresh run. A file that prints nothing is not opened for such an edit.
#[test]
fn the_line_under_a_goal_follows_what_the_header_passes_on() {
    let face = |names: &str| {
        format!(
            "pub from Prim.Native.Nat use {names}\nuse Prim.Native.Nat as N\n\nabbrev pub G : Type 0\nG = N.◌≤◌ 1 2\n"
        )
    };
    let files = [
        ("c/src/Lib.antt", "mod Face\nmod App\nmod Quiet\n"),
        (
            "c/src/App.antt",
            "from c.Face use G\n\nf : G → G\nf g = ?\n",
        ),
        (
            "c/src/Quiet.antt",
            "from c.Face use G\n\nq : G → G\nq g = g\n",
        ),
    ];
    let root = project_of("passed-on", &files);
    for (names, line) in [
        ("ℕ", "from Prim.Native.Nat use ◌≤◌"),
        ("ℕ, ◌≤◌", "from c.Face use ◌≤◌"),
        ("ℕ", "from Prim.Native.Nat use ◌≤◌"),
    ] {
        let is_warm = root.join("cache").exists();
        std::fs::write(root.join("c/src/Face.antt"), face(names)).expect("a file");
        let said = |path: &str| {
            let o = Command::new(common::antt_program())
                .env("ANTT_CACHE_DIR", root.join("cache"))
                .env("ANTT_CACHE_DEBUG", "1")
                .args(["check", "--allow-holes", "--allow-native-ext", "nat"])
                .arg(root.join(path))
                .output()
                .expect("antt runs");
            String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned()
        };
        let (said, goal) = (said("c/src"), said("c/src/App.antt"));
        assert!(goal.contains(line), "{names}: {goal}");
        let made_again = |it: &str| it.contains("c.Quiet") && it.contains("elaborating");
        assert_eq!(said.lines().any(made_again), !is_warm, "{names}: {said}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// Projections right behind an operator's last part are told their parentheses, with all the projections after them.
#[test]
fn projections_behind_an_operator_are_told_their_parentheses() {
    let told = |term: &str| {
        let text = format!(
            "⟨◌⟩ : Unit {{0}} → (Unit {{0}} × Unit {{0}}) × Unit {{0}}\n⟨ a ⟩ = ((a, a), a)\n\nx : Unit {{0}}\nx = {term}\n"
        );
        let root = project_of("operator", &[("c/src/Lib.antt", &text[..])]);
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let said = told("⟨ tt ⟩.0.1").1;
    assert!(said.contains("in parentheses: `(… ⟩).0.1`"), "{said}");
    assert_eq!(told("(⟨ tt ⟩).0.1").0, Some(0));
}

/// Where a child of the module hides a library, antt writes the library's names behind `package.`, so that what it prints reads back. The root's text never writes the type
/// that the refusal prints: `mk` has it from another module. Without the child the same type is printed with no word before it.
#[test]
fn a_print_keeps_clear_of_a_child_that_hides_a_library() {
