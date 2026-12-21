












                    .all(|(n, member)| n.ends_with(member)),
                    .iter()
                    .zip(others)
                && notes
            !run(&["check"], target).contains("each task was allowed"),
            "  `search` tries a listed term, then `refl`, then, of hypotheses that fit alike, the one that is bound last in the text, which need not be the last that a goal lists.",
            "  There is no `Prop`, and another proof would give the `abbrev` another value.",
            "  To choose the proof yourself, write that term in place of the call of `search`.",
            "  Where all that finds nothing, it tries the fields of a hypothesis that is a record",
            "2 declaration(s) admitted, 0 rejected, 0 with holes; 1 error outside any declaration"
            ":10:46: note: this stands under a face or hypothesis that can never hold here (with `i = 0` assumed it reads `0 = 1`), so it is not checked or used: the empty system `[ ]` stands for it"
            ":7:8: DependsOnUnadmitted: 3 declarations that depend on `bad`, which was rejected, were not checked: d1, d2 (via d1), d3 (via d2)"
            "A.antt:12:12: TypeMismatch: too many arguments for this constructor (in `bad`)"
            "data Two : Type 0 where\n  ff tt : Two\n",
            "from c.L use N, z\nuse c.L as L\n\npub ok : N\nok = z\n\npub m : N\nm = L.p\n\npub n : N\nn = m\n\npub p : N\np = n\n",
            "Lines.antt:10:9: note: `search` made no use of `tz` (in `p`)",
            "Lines.antt:10:9: note: `search` stands in the body of an `abbrev`, with which others compute wherever it unfolds, so the proof that it found is part of what others read: `ts n t`. (in `p`)",
            "pub data N : Type 0 where\n  z : N\n\nbad : N\nbad = z z\n\npub p : N\np = bad\n",
            "src/A.antt:12:12: TypeMismatch: too many arguments for this constructor (in `bad`)"
            "src/L.antt",
            "src/X.antt",
            "{name}: {said}"
            "{name}: {said}"
            "{target:?}"
            "{target:?}"
            &project.join("src/Two.antt"),
            .arg("--allow-holes")
            .arg("--no-cache")
            .arg("--no-cache")
            .arg("--no-cache")
            .arg("check")
            .arg("check")
            .arg(&file)
            .arg(target)
            .args(["check", "."])
            .args(args)
            .args(args)
            .contains(&format!("; each task was allowed {}", said(steps / 2)))
            .current_dir(&dir)
            .current_dir(&dir)
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .output()
            .output()
            .output()
            .output()
            // (a project: keep the session from writing cache markers under ~/.cache/antt)
            // (at the name `d1`, after its mark)
            matches!(&with(": TypeMismatch: ")[..], [e] if e.contains("in `fb`")),
            notes.len() == others.len()
            run(&[&["check"], &raised[..]].concat(), target).contains(&both),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            |kind: &str| -> Vec<&str> { said.lines().filter(|l| l.contains(kind)).collect() };
        !stdout.contains("goal ? in `two`"),
        !stdout.contains("goal ?"),
        "--memory-limit",
        "--step-limit",
        "a directory check prints no goal block:\n{stdout}"
        "an import's goals are not listed:\n{stdout}"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev id : ℕ → ℕ\nid n = n\n\ninfixl 6 ◌+◌\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev bad : ℕ\nbad = zero zero\n\nabbrev d1 : ℕ\nd1 = bad\n\nabbrev d2 : ℕ\nd2 = d1\n\nabbrev d3 : ℕ\nd3 = d2\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev t : ℕ\nt = let k = (zero , zero) in zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev bad : ℕ\nbad = zero zero\n\nabbrev w : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → P bad\nw i = mk zero\n\nabbrev u : ℕ\nu = let x = w in zero\n",
        "errors are printed in full:\n{stdout}"
        "from probe.A use ℕ, suc, two\n\nabbrev pub four : ℕ\nfour = suc ?f\n",
        "one line for the cascade, not one per dependent: {stdout}"
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub two : ℕ\ntwo = suc ?\n\nabbrev three : ℕ\nthree = suc (suc {! zero !})\n\nabbrev bad : ℕ\nbad = zero zero\n",
        "{err}"
        "{err}"
        "{err}"
        "{said}"
        "{said}"
        "{stderr}"
        "{stderr}"
        "{stderr}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        &file,
        &file,
        &file,
        &file,
        &format!("{gib}GiB"),
        &steps.to_string(),
        (
        (
        (
        (
        ("antt-project.json", "{ \"name\": \"c\" }\n"),
        ("src/Lib.antt", "pub mod L\npub mod X\n"),
        ("Three.antt", THIRD, FZ, &["(in `fz`)", "(in `fa`)"][..]),
        ("Two.antt", "", "", &["(in `fa`)"][..]),
        (&core, "T : Type 1\nT = Type 0\n"),
        (&plain["clean"], &under["clean"]),
        (&project.join("antt-project.json"), r#"{"name":"p"}"#),
        (&surface, "data ℕ : Type 0 where\n  zero : ℕ\n"),
        (&true.into(), &true.into())
        (said.lines()).find(|l| l.contains(": note: refused with its `mutual` block: see `fa` "));
        )
        ),
        ),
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
        .arg("--no-cache")
        .arg("--no-cache")
        .arg("check")
        .arg("check")
        .arg("check")
        .arg("check")
        .arg("check")
        .arg("check")
        .arg("Lines.antt")
        .arg(&file)
        .arg(&file)
        .arg(&file)
        .arg(&file)
        .arg(&file)
        .collect();
        .current_dir(&dir)
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .filter(|l| l.contains(": NotStructural: "))
        .join(format!("antt-cli-advice-{}", std::process::id()));
        .join(format!("antt-cli-cascade-namesake-{}", std::process::id()));
        .join(format!("antt-cli-cascade-never-{}", std::process::id()));
        .join(format!("antt-cli-cascade-{}", std::process::id()));
        .join(format!("antt-cli-goals-{}", std::process::id()));
        .join(format!("antt-cli-limits-{}", std::process::id()));
        .join(format!("antt-cli-note-label-later-{}", std::process::id()));
        .join(format!("antt-cli-note-label-{}", std::process::id()));
        .join(format!("antt-cli-note-lines-{}", std::process::id()));
        .join(format!("antt-cli-summary-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .output()
        .output()
        .output()
        .output()
        .output()
        .output()
        1,
        [
        ],
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(stdout.contains(line), "run {run}: {stdout}");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {out:?}");
        common::write(&file, text).expect("write");
        common::write(dir.join(file), text).expect("write");
        common::write(file, text).expect("write");
        dir.join("lone/One.antt"),
        dir.join("lone/One.core.antt"),
        dir.join("p"),
        doc["trust"].clone()
        err.contains(
        err.contains("1 declaration(s) admitted, 4 rejected"),
        err.contains("4 declaration(s) admitted, 1 rejected"),
        let doc: serde_json::Value = serde_json::from_str(&out).expect("the report is JSON");
        let file = dir.join(name);
        let line = "3 declarations that depend on another module's `p`, which was not admitted, were not checked: m, n (via m), p (via n)";
        let notes = with(": note: refused with its `mutual` block: see `fb` ");
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = run(&[&["report"], args].concat(), &surface);
        let said = String::from_utf8_lossy(&out.stdout);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let text = format!("{DATA}{sort}\nabbrev mutual\n{first}{FA}{FB}");
        let with =
        matches!(&errors[..], [e] if e.contains("in `fa`")),
        one(&["--memory-limit", "16GiB"]).contains(&format!("; each task was allowed {bytes}"))
        one(&["--step-limit", &half])
        said.lines().collect::<Vec<&str>>(),
        serde_json::json!({"steps": 2 * steps, "parts_of_very_large_terms": 64 * steps, "memory_bytes": 16u64 << 30})
        src.join("A.antt"),
        src.join("B.antt"),
        std::fs::create_dir_all(file.parent().expect("a parent")).expect("tmp dir");
        stderr.contains("A.antt: 1 declaration(s) admitted, 1 rejected, 2 with holes (2 holes; admitted by their signatures: --allow-holes)"),
        stderr.contains("B.antt: 0 declaration(s) admitted, 0 rejected, 1 with holes (1 hole; admitted by their signatures: --allow-holes)"),
        stderr.contains("src/A.antt: module `probe.A` (imported) has 2 holes in 2 declaration(s), admitted by their signatures (--allow-holes); `antt check --allow-holes src/A.antt` shows them"),
        stdout.contains(
        stdout.contains(
        stdout.contains(
        stdout.contains(
        stdout.contains("needs a type here; use a typed `let`"),
        stdout.contains("src/B.antt:4:12: goal ?f in `four`"),
        stdout.matches("DependsOnUnadmitted").count(),
        String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned()
        under["limits"],
        |steps_used: u64| format!("{steps_used} steps (--step-limit; the default is {steps})");
    )
    )
    )
    )
    )
    )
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
    );
    );
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    // (a raised limit leaves nothing unchecked)
    // (the two lone files in a scratch library's folder, and the project beside that folder, not in it)
    // (the value of an untyped `let` must say its own type, and a tuple does not)
    // `bad` is rejected; d1 mentions bad, d2 mentions d1, d3 mentions d2
    // `bad` is rejected; w's type mentions bad where `i = 0` and `i = 1` both hold; u mentions w
    // A: two holes and one rejected declaration; B imports A and has one hole of its own
    // one limit alone, a size that is no whole number of GiB, a lowered limit, a flag at the default
    // stdout and stderr together
    // the directory: no goal block anywhere; the error in full; counts on the summary lines
    // the file: its own goal block; the import's holes counted with where to list them, its error in full
    // two admitted declarations and one fixity line that names nothing declared here
    ] {
    ] {
    ] {
    ];
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!one(&at_the_default).contains("each task was allowed"));
    assert!(!stdout.contains("DependsOnUnadmitted"), "{stdout}");
    assert!(note.is_some_and(|n| n.ends_with("(in `fb`)")), "{said}");
    assert!(one(&["--memory-limit", "1536MiB"]).contains("allowed 1536MiB of values"));
    assert!(plain.get("limits").is_none(), "{plain}");
    assert!(run(&[&["check", "--timings"], &raised[..]].concat(), &core).contains(&both));
    assert!(trust(&at_the_default).get("limits").is_none());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir.join("lone"));
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(&file, TEXT).expect("write");
    common::write(&file, TEXT).expect("write");
    common::write(dir.join("antt-project.json"), "{ \"name\": \"probe\" }\n").expect("write");
    const DATA: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data A : Type 0 where\n    a0 : A\n    a1 : B → A\n  data B : Type 0 where\n    b1 : A → B\n";
    const FA: &str = "  fa : A → ℕ\n  fa a0 = zero\n  fa (a1 b) = go (suc zero) (fb b)\n    where\n      go : ℕ → ℕ → ℕ\n      go zero zero = zero\n      go zero (suc m) = suc m\n      go (suc n) zero = suc n\n      go (suc n) (suc m) = go (suc (suc n)) m\n";
    const FB: &str = "  fb : B → ℕ\n  fb (b1 a) = a\n";
    const FZ: &str = "  fz : C → ℕ\n  fz (c1 a) = zero\n";
    const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T : ℕ → Type 0 where\n  tz : T zero\n  ts : (n : ℕ) → T n → T (suc n)\n\nabbrev p : (n : ℕ) → T n → T (suc n)\np n t = search (ts, tz)\n";
    const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Two : Type 0 where\n  lo : Two\n  hi : Two\n\nabbrev idx : Two → ℕ\nidx lo = zero\nidx hi = suc zero\n\nabbrev fst2 : ℕ → ℕ → ℕ\nfst2 x y = x\n\ndata Vc : ℕ → Type 0 where\n  vz : Vc zero\n  vz1 : Vc zero → Vc zero\n  vo : Vc (suc zero)\n  vo1 : Vc (suc zero) → Vc (suc zero)\n\nmutual\n  data A : Type 0 where\n    a0 : A\n    a1 : B → A\n  data B : Type 0 where\n    b1 : A → B\n\nabbrev mutual\n  fa : A → ℕ\n  fa a0 = zero\n  fa (a1 b) = fst2 (fb b) (h lo vz)\n    where\n      h : (c : Two) → Vc (idx c) → ℕ\n      h lo vz = zero\n      h lo (vz1 t) = h lo t\n      h hi vo = zero\n      h hi (vo1 t) = h hi t\n  fb : B → ℕ\n  fb (b1 a) = go (suc zero) (fa a)\n    where\n      go : ℕ → ℕ → ℕ\n      go zero zero = zero\n      go zero (suc m) = suc m\n      go (suc n) zero = suc n\n      go (suc n) (suc m) = go (suc (suc n)) m\n";
    const THIRD: &str = "  data C : Type 0 where\n    c1 : A → C\n";
    for (file, text) in [
    for (file, text) in [
    for (name, sort, first, others) in [
    for run in 0..3 {
    for target in [&surface, &core, &project] {
    let (plain, under) = (trust(&[]), trust(&raised));
    let (stdout, stderr) = run(&[dir.as_os_str()]);
    let (stdout, stderr) = run(&[std::ffi::OsStr::new("src/B.antt")]);
    let (steps, gib) = (default.max_steps, default.max_bytes >> 30);
    let (surface, core, project) = (
    let (twice, half) = ((2 * steps).to_string(), (steps / 2).to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let at_the_default = [
    let both = format!("; each task was allowed {} and {bytes}", said(2 * steps));
    let bytes = format!("16GiB of values (--memory-limit; the default is {gib}GiB)");
    let default = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let err = String::from_utf8_lossy(&out.stderr);
    let err = String::from_utf8_lossy(&out.stderr);
    let err = String::from_utf8_lossy(&out.stderr);
    let errors: Vec<&str> = (said.lines())
    let file = dir.join("Advice.antt");
    let file = dir.join("Cascade.antt");
    let file = dir.join("CascadeNever.antt");
    let file = dir.join("Later.antt");
    let file = dir.join("Lines.antt");
    let file = dir.join("Stray.antt");
    let note =
    let one = |args: &[&str]| run(&[&["check"], args].concat(), &surface);
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let raised = ["--step-limit", &twice, "--memory-limit", "16GiB"];
    let run = |args: &[&std::ffi::OsStr]| {
    let run = |args: &[&str], target: &std::path::Path| {
    let said =
    let said = String::from_utf8_lossy(&out.stdout);
    let said = String::from_utf8_lossy(&out.stdout);
    let src = dir.join("src");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let trust = |args: &[&str]| {
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::create_dir_all(&src).expect("tmp dir");
    std::fs::create_dir_all(dir.join("src")).expect("tmp dir");
    std::fs::remove_dir_all(&dir).expect("the test's own directory");
    }
    }
    }
    }
    }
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
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt check FILE`'s closing line counts declarations by what became of them; an error that
//! `pub` on a clause) is not a declaration and is counted apart, after them (`antt report`
//! belongs to no declaration (a clause before any signature, a fixity line naming nothing,
//! its errors printed in full and its holes COUNTED on its summary line — checking that module's
//! lists it as the entry of kind `none`). And goal blocks are printed for the file
//! NAMED on the command line only: a module it imports, and every module of `antt check DIR`, has
//! own file lists them. And a check that accepts under a step or memory limit that is not the default
//! says so on its closing line, and `antt report` under `trust`.
/// "Dead positions"). It is admitted with a note at the text, and no cascade starts.
/// `antt check DIR` prints no goal block — each module's summary line carries its hole count —
/// `m` waits on `L.p`, and not on the file's own `p`, which stands later and waits on `m`. The line is the same from nothing and over the cache.
/// `reject/clauses/AFaultInOneMemberIsNotToldAtAnothersHelper`, as it stands and with a third member before the two.
/// A declaration whose type mentions a rejected one only under a cofibration that can never hold does
/// A note that does not fit 200 bytes is printed in lines, a sentence to a line. The first has the form of a note of one line: it
/// A printed note on a refused `mutual` block is labeled by the member in whose text it stands. The refusal is `fb`'s. Each other member has a
/// A verdict reached under a raised limit is one a plain run may not reach, so a check that accepts
/// An error's advice is kept apart from what it found; the text prints both.
/// begins with the note's own first words and ends in the declaration's name. The others are two spaces in. A note that fits is one line.
/// from an earlier argument. The refusal is told of `fa`, and the note stands at `fb`'s name.
/// goal blocks, and for a holed module it imports one line with the count and where to get them.
/// not depend on it: nothing of the text that stands there is elaborated (docs/kernel/cubical.md
/// note at its own name that it is refused with its block. The text is that of
/// So it is where the refusal stands in a `where` function of the first member: `h` recurses on an argument whose type's index, `idx c`, is computed
/// states each limit that is not the default on its closing line, and `antt report` under `trust`.
/// while an error in any module is still printed in full; `antt check FILE` prints the named file's
fn a_cascade_does_not_take_another_modules_name_for_a_later_one_of_the_file() {
fn a_dependency_cascade_is_one_line_per_root_cause() {
fn a_long_note_is_printed_in_lines() {
fn a_note_on_a_refused_block_is_labeled_by_the_member_in_which_it_stands() {
fn a_refusal_in_a_helper_is_labeled_by_the_member_under_which_the_helper_stands() {
fn an_error_outside_any_declaration_is_not_a_rejected_declaration() {
fn an_errors_advice_is_printed_after_what_it_found() {
fn goal_blocks_are_the_named_files_only() {
fn limits_that_are_not_the_defaults_are_stated() {
fn text_under_a_cofibration_that_never_holds_brings_no_dependency() {
mod common;
use std::process::Command;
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
