
























                dir.antt(&["check", "--no-cache", "--step-limit", steps, "T.antt"]);
            !limits.is_empty() && limits.iter().all(|l| l == "stack"),
            !limits.is_empty() && limits.iter().all(|l| l == limit),
            "\nabbrev g{d} : ℕ → ℕ → ℕ\ng{d} zero y{d} = y{d}\ng{d} (suc n{d}) z{d} = z{d}\n"
            "out-of-memory",
            "term-arena",
            "{args:?}: {err}"
            "{args:?}: {limits:?}"
            "{file}: {limits:?}"
            "{file}: {limits:?}"
            "{NAT}abbrev pub k : Type 1\nk = Type 0\n\nabbrev pub n : ℕ\nn = {open}zero{close}\n"
            &["--arena-nodes", "65536", "Fine.antt"],
            ("500000", 3, "verdict step-limit:"),
            ("5000000", 1, "TypeMismatch"),
            .args(args)
            .collect::<Vec<_>>()
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .join(format!("antt-out-of-room-{tag}-{}", std::process::id()));
            .map(after)
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            3,
            assert!((out + &err).contains(said), "{pick}{steps}: {err}");
            assert_eq!(code, Some(status), "{pick}{steps}: {out}\n{err}");
            err.contains(&format!("verdict {named}:")),
            let (code, out, err) =
            limits.len() >= 2 && limits.iter().all(|l| l == "stack"),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
        ")".repeat(3_000_000)
        "abbrev by : C (B → B) zero → B\nby h = search (w)\n\nabbrev pick : B\npick = by (record {c = B.no})\n",
        "abbrev pick : B\npick = first_of (search (w), search (n))\n",
        "abbrev wrong : Type 0\nwrong = Type 0\n",
        "suc (".repeat(3_000_000),
        "{NAT}abbrev n : ℕ\nn = {}zero{}\n",
        (
        (
        ("src/D.antt", "from l.A use ℕ\nfrom Nope use x\n"),
        ("src/E.antt", "from Nope use x\nfrom l.A use ℕ\n"),
        (&["Deep.antt"][..], "stack", "out-of-stack", 3),
        (json.lines().filter(|l| l.trim_start().starts_with(&key)))
        )
        )
        ),
        );
        );
        );
        );
        );
        // (and is told which line is its own to mend)
        // (the file's own stop, and that of each module beneath it)
        ] {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(err.contains("verdict out-of-stack:"), "{file}: {err}");
        assert!(out.contains("\"not_had\":"), "{file}: {out}");
        assert!(out.contains("module `Nope`: "), "{file}: {out}\n{err}");
        assert_eq!(code, Some(0), "{file}: {out}\n{err}");
        assert_eq!(code, Some(1), "{file}: {out}\n{err}");
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
        assert_eq!(code, Some(3), "{file}: {err}");
        assert_eq!(code, Some(3), "{file}: {err}");
        assert_eq!(code, Some(3), "{file}: {out}\n{err}");
        assert_eq!(code, Some(status), "{args:?}: {err}");
        assert_eq!(code, Some(status), "{args:?}: {out}\n{err}");
        assert_eq!(verdict, "out-of-stack", "{file}: {out}");
        assert_eq!(verdict, "out-of-stack", "{file}: {out}");
        assert_eq!(verdict, named, "{args:?}: {out}");
        common::remove_file(dir.0.join(file)).expect("removed");
        common::scratch_project(&dir);
        common::write(dir.0.join("T.antt"), text).expect("a file");
        common::write(dir.0.join(file), lines).expect("a file");
        common::write(dir.0.join(file), text).expect("a file");
        Dir(dir)
        dir.0.join("src/C.antt"),
        fine += &format!(
        for (steps, status, said) in [
        format!(
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        let (code, out, err) = dir.antt(&["report", "--no-cache", file]);
        let (code, out, err) = dir.antt(&["report", "--no-cache", file]);
        let (code, out, err) = dir.antt(&[&["check", "--no-cache"], args].concat());
        let (code, out, err) = dir.antt(&[&["report", "--no-cache"], args].concat());
        let (open, close) = ("suc (".repeat(depth), ")".repeat(depth));
        let (verdict, limits) = verdict_and_limits(&out);
        let (verdict, limits) = verdict_and_limits(&out);
        let (verdict, limits) = verdict_and_limits(&out);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let key = format!("\"{name}\":");
        let out = Command::new(common::antt_program())
        let text = format!("abbrev pub x : Type 1\nx = l.{module}.k\n");
        let text = format!("{HEAD}{pick}\naxiom ax : El pick\n\nboom : ⊥\nboom = ax\n");
        r#"{"name": "s", "src": ".", "axioms": ["s.T.ax"], "native-extensions": ["nat"]}"#;
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::create_dir_all(dir.0.join(sub)).expect("a directory");
        }
    (field("verdict").pop().unwrap_or_default(), field("limit"))
    )
    );
    .expect("a file");
    // (deep enough for the elaborator's recursion to meet the stack, not for the parser's)
    // a numeral nested deeper than the reader's stack follows: the parser stops the file
    // a text that is fine, in an arena too small for its names
    // beside a `use` line that names no module the file is refused, whichever of the two lines comes first
    ] {
    ] {
    ] {
    assert!(err.contains("verdict out-of-stack:"), "{err}");
    assert!(err.contains("verdict step-limit:"), "{err}");
    assert!(limits.iter().all(|l| l == "steps"), "{limits:?}");
    assert!(out.contains(told) || err.contains(told), "{out}\n{err}");
    assert_eq!((&*verdict, limits.len()), ("rejected:user", 0), "{out}");
    assert_eq!(code, Some(1), "{err}");
    assert_eq!(code, Some(1), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(verdict, "step-limit", "{out}");
    common::lay_project(&dir.0, project);
    common::write(
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    common::write(dir.0.join("app/Main.antt"), main).expect("a file");
    common::write(dir.0.join("base/A.antt"), a).expect("a file");
    common::write(dir.0.join("base/B.antt"), b).expect("a file");
    common::write(dir.0.join("Deep.antt"), deep).expect("a file");
    common::write(dir.0.join("Fine.antt"), fine).expect("a file");
    common::write(dir.0.join("src/A.antt"), a(3)).expect("a file");
    common::write(dir.0.join("src/A.antt"), a(3_000_000)).expect("a file");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    common::write(dir.0.join("src/A.antt"), unclosed).expect("a file");
    common::write(dir.0.join("src/B.antt"), "pub from l.A use k\n").expect("a file");
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    common::write(dir.0.join("src/C.antt"), c).expect("a file");
    const HEAD: &str = "use Prim.Native.Nat.{suc, zero, ℕ}
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Dir {
    for (args, limit, named, status) in [
    for (file, lines) in [
    for (file, module) in files.iter().zip(["A", "B"]) {
    for d in 0..2_000 {
    for file in ["src/B.antt", "src/C.antt"] {
    for file in files {
    for file in files {
    for jobs in ["1", "2"] {
    for jobs in ["1", "2"] {
    for pick in [
    for sub in ["app", "base"] {
    let (_, out, _) = dir.antt(&["report", "--no-cache", "--step-limit", "1", "Fine.antt"]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "--step-limit", "1", "Fine.antt"]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "app/Main.antt"]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    let (code, out, err) = dir.antt(&["report", "--no-cache", "src/C.antt"]);
    let (open, close) = ("suc (".repeat(3_000_000), ")".repeat(3_000_000));
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let (verdict, limits) = verdict_and_limits(&out);
    let (verdict, limits) = verdict_and_limits(&out);
    let a = format!("{NAT}abbrev pub n : ℕ\nn = {open}zero{close}\n");
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    let a = |depth: usize| {
    let after = |line: &str| line.split('"').nth(3).unwrap_or_default().to_string();
    let b = "from base.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n\nabbrev pub fine : Type 1\nfine = Type 0\n";
    let b = "from l.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n";
    let b = "from l.A use ℕ\n\nabbrev pub x : Type 1\nx = Type 0\n";
    let c = "from l.B use x\n\nabbrev pub y : Type 1\ny = x\n";
    let deep = format!(
    let dir = Dir::new("deps");
    let dir = Dir::new("import");
    let dir = Dir::new("limits");
    let dir = Dir::new("look-up");
    let dir = Dir::new("path");
    let dir = Dir::new("waits");
    let field = |name: &str| {
    let files = ["src/T.antt", "src/U.antt"];
    let main = "from base.B use fine\n\nabbrev pub x : Type 1\nx = fine\n";
    let mut fine = NAT.to_string();
    let project =
    let project = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
    let project = r#"{"name": "l"}"#;
    let project = r#"{"name": "l"}"#;
    let project = r#"{"name": "l"}"#;
    let told = "src/B.antt:1:6: Scope: module `l.A`: could not be checked, because a limit was met (deep nesting";
    let unclosed = format!("{NAT}abbrev pub n : ℕ\nn = (((\n");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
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
    };
    };
  c : B
  yes no : B
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! its own and exits 3, and `antt report` gives the verdict (`out-of-memory`, `out-of-stack`, `step-limit`) and
//! limit (here the term arena, the stack and the step limit) is no rejection. `antt check` says so in a line of
//! names the limit.
//! The verdicts at a limit through the command line (docs/elaborator/s5-metavariables.md §5.7): a refusal at a
/// A file whose import the parser stopped for the stack stops at its `use` line, and is not rejected: that error says
/// A fresh directory, removed on drop.
/// A module that only waits on one that could not be checked does not make a directory's check a
/// A tactic's look-up whose comparison the kernel cannot finish ends the call: neither the row nor the search takes another term.
/// Likewise a file whose TERM names such a module by its whole path, with no `use` line, and one that so names a module which passes on a name of it. Either text is right: over a
/// module that can be read it is accepted.
/// only waits on another that ran out of stack does not make the directory's check a rejection either.
/// parse is refused, and so is what imports it.
/// rejection; beside a module with an error of the user's it is one.
/// The same across libraries: in the session of a library that depends on them, a dependency's module that
/// The verdict of `antt report`'s JSON, and the `limit` of each error in it.
/// which limit is behind it. The same for a file that imports that one, and for their folder. An import that does not
abbrev El : B → Type 0
abbrev F : Type 0 → Type 0
abbrev n : B
abbrev spin : ℕ → ℕ
abbrev w : ⦃k : C (B → B) zero⦄ → B
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const UP: &str = "abbrev up : ℕ → ℕ\nup n = suc n\n";
data B : Type 0 where
El B.no = ⊥
El B.yes = Unit {0}
F A = A → A
fn a_dependencys_module_that_waits_on_another_that_ran_out_of_stack() {
fn a_directory_in_which_one_module_waits_on_another_that_could_not_be_checked() {
fn a_file_whose_import_met_the_stack_could_not_be_told() {
fn a_file_whose_term_names_by_a_path_a_module_that_met_the_stack_could_not_be_told() {
fn a_limit_that_a_tactics_look_up_meets_ends_the_call() {
fn at_the_stack_the_arena_and_the_step_limit_antt_could_not_tell() {
fn verdict_and_limits(json: &str) -> (String, Vec<String>) {
i = record {c = B.yes}
impl Dir {
impl Drop for Dir {
instance abbrev i : {A : Type 0} → C (F A) (spin 6000000)
mod common;
n = B.no
record C (A : Type 0) (n : ℕ) : Type 0 where
spin (suc n) = spin n
spin zero = zero
struct Dir(std::path::PathBuf);
use std::process::Command;
w ⦃k⦄ = k.c
}
}
}
}
}
}
}
}
}
