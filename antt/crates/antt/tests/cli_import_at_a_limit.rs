// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `antt check FILE` says of an imported module that only met a limit, and of one that only waits on such a module:
//! that, and not "has errors"; and it counts such modules apart from those with errors. And what `antt report` and a project's tally make of the
//! two.

mod common;

use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
/// (items at column 5, and then a line at column 3: refused where it is read, whatever the limits)
const LAYOUT_ERROR: &str = "pub data 𝔹 : Type 0 where\n    tt : 𝔹\n  ff : 𝔹\n";

/// A project of one library `l` with these modules, in a folder of its own; and both streams and the status of `antt check --no-cache ARGS` there.
fn check(tag: &str, modules: &[(&str, &str)], args: &[&str]) -> (Option<i32>, String) {
    let (code, out, err) = antt(tag, modules, "check", args);
    (code, out + &err)
}

/// Likewise the status of `antt report --no-cache ARGS`, and its document.
fn report(tag: &str, modules: &[(&str, &str)], args: &[&str]) -> (Option<i32>, serde_json::Value) {
    let (code, out, err) = antt(tag, modules, "report", args);
    let doc = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}{err}"));
    (code, doc)
}

/// The status and the two streams of `antt COMMAND --no-cache ARGS` in such a project.
fn antt(
    tag: &str,
    modules: &[(&str, &str)],
    command: &str,
    args: &[&str],
) -> (Option<i32>, String, String) {
    let dir = std::env::temp_dir().join(format!(
        "antt-import-at-a-limit-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("a folder");
    common::write(dir.join("antt-project.json"), r#"{"name": "l"}"#).expect("written");
    for (module, text) in modules {
        common::write(dir.join(format!("src/{module}.antt")), text).expect("written");
    }
    let out = (Command::new(common::antt_program())
        .current_dir(&dir)
        .args([command, "--no-cache"])
        .args(args)
        .output())
    .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// An import that met the step limit: its line says so and names the limit, the summary counts it so, and "errors" is said of no import. The verdict's line, which says that
/// nothing was found wrong, is no longer contradicted from above.
#[test]
fn an_import_that_met_a_limit_is_said_to_have_met_it() {
    let uses = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
    let (code, said) = check(
        "alone",
        &[("A", NAT), ("B", uses)],
        &["--step-limit", "1", "src/B.antt"],
    );
    assert_eq!(code, Some(3), "{said}");
    assert!(
        said.contains("src/A.antt: module `l.A` (imported) met a limit (step-limit)\n"),
        "{said}"
    );
    assert!(
        said.contains("; not accepted: 1 imported module met a limit (named above)"),
        "{said}"
    );
    assert!(
        !said.contains("has errors") && !said.contains("have errors"),
        "{said}"
    );
    assert!(
        said.contains("verdict step-limit: nothing here was found wrong"),
        "{said}"
    );
    // (PREMISE: with room the same texts are accepted)
    let (code, said) = check("room", &[("A", NAT), ("B", uses)], &["src/B.antt"]);
    assert_eq!(code, Some(0), "{said}");
}

/// Beside an import with an error of its own, each is said as it is and counted apart.
#[test]
fn imports_with_errors_and_imports_at_a_limit_are_counted_apart() {
    let uses =
        "from l.A use ℕ, zero\nfrom l.C use ℕ as N\nfrom l.W use 𝔹\n\nabbrev pub z : ℕ\nz = zero\n";
    let modules = [("A", NAT), ("C", NAT), ("W", LAYOUT_ERROR), ("B", uses)];
    let (code, said) = check("mixed", &modules, &["--step-limit", "1", "src/B.antt"]);
    assert_eq!(code, Some(1), "{said}");
    for line in [
        "src/A.antt: module `l.A` (imported) met a limit (step-limit)\n",
        "src/C.antt: module `l.C` (imported) met a limit (step-limit)\n",
        "src/W.antt: module `l.W` (imported) has errors\n",
        "; not accepted: 1 imported module has errors, 2 imported modules met a limit (named above)",
    ] {
        assert!(said.contains(line), "no {line:?} in: {said}");
    }
}

/// `big` outgrows a memory limit of 1MiB, and the rest of the module does not.
const HEAVY: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
    abbrev pub double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\n\
    abbrev pub ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
    abbrev pub x : ℕ\nx = double (double (double (double (double (double (double (double (double (double (double (double ten)))))))))))\n\n\
    abbrev pub T : Type 0\nT = Id {0} ℕ (double x) (x + x)\n\n\
    abbrev pub big : T\nbig = refl\n";

/// A heavy lemma with users, the ordinary shape: one module meets the limit, and those above it only wait on it: declarations of theirs were skipped, and that is
/// what is said of them. "errors" is said of no import, above a verdict's line which says that nothing was found wrong.
#[test]
fn an_import_that_only_waits_on_one_at_a_limit_is_said_to_wait() {
    let modules = [
        ("Hv", HEAVY),
        (
            "W",
            "from l.Hv use T, big\n\nabbrev pub uses : T\nuses = big\n",
        ),
        (
            "Mid",
            "from l.Hv use T\nfrom l.W use uses\n\nabbrev pub again : T\nagain = uses\n",
        ),
        (
            "Top",
            "from l.Mid use again\n\nabbrev pub t : Type 1\nt = Type 0\n",
        ),
    ];
    let (code, said) = check(
        "waits",
        &modules,
        &["--memory-limit", "1MiB", "src/Top.antt"],
    );
    assert_eq!(code, Some(3), "{said}");
    for line in [
        "src/Hv.antt: module `l.Hv` (imported) met a limit (memory-limit)\n",
        "src/W.antt: module `l.W` (imported) has declarations skipped because of other modules\n",
        "src/Mid.antt: module `l.Mid` (imported) has declarations skipped because of other modules\n",
        "; not accepted: 1 imported module met a limit, 2 imported modules have declarations skipped because of other modules (named above)",
        "verdict memory-limit: nothing here was found wrong",
    ] {
        assert!(said.contains(line), "no {line:?} in: {said}");
    }
    assert!(
        !said.contains("has errors") && !said.contains("have errors"),
        "{said}"
    );
    // (PREMISE: with room the same texts are accepted)
    let (code, said) = check("waits-room", &modules, &["src/Top.antt"]);
    assert_eq!(code, Some(0), "{said}");
}

/// So also where what it waits on has an error: the error is said of the module that has it.
#[test]
fn an_import_that_only_waits_on_one_with_an_error_is_said_to_wait() {
    let modules = [
        (
            "A",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub wrong : ℕ\nwrong = ℕ\n",
        ),
        (
            "W",
            "from l.A use ℕ, wrong\n\nabbrev pub uses : ℕ\nuses = wrong\n",
        ),
        (
            "Top",
            "from l.W use uses\n\nabbrev pub t : Type 1\nt = Type 0\n",
        ),
    ];
    let (code, said) = check("waits-on-an-error", &modules, &["src/Top.antt"]);
    assert_eq!(code, Some(1), "{said}");
    for line in [
        "src/A.antt: module `l.A` (imported) has errors\n",
        "src/W.antt: module `l.W` (imported) has declarations skipped because of other modules\n",
        "; not accepted: 1 imported module has errors, 1 imported module has declarations skipped because of other modules (named above)",
    ] {
        assert!(said.contains(line), "no {line:?} in: {said}");
    }
}

/// The heavy lemma's module, two that wait on it one above the other, and a module above them that uses nothing of theirs.
const WAITING_ON_A_LIMIT: [(&str, &str); 4] = [
    ("Hv", HEAVY),
    (
        "W",
        "from l.Hv use T, big\n\nabbrev pub uses : T\nuses = big\n",
    ),
    (
        "Mid",
        "from l.Hv use T\nfrom l.W use uses\n\nabbrev pub again : T\nagain = uses\n",
    ),
    (
        "Top",
        "from l.Mid use again\n\nabbrev pub t : Type 1\nt = Type 0\n",
    ),
];

