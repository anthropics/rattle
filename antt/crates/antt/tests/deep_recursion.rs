










                "--step-limit",
                "-j",
                "1",
                "check",
                "T : Type 1\nT = ({} : Type 0) → (let y : {annotation} = Type 0 in Type 0)\n",
                && (both.contains("deep recursion") || both.contains("nested too deep to "))
                && both.contains("--step-limit")
                && both.contains("`convn10M`"),
                && both.contains("stopped at the step limit (50000000 steps")
                .join(format!("antt-test-cache-{}", common::unique())),
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                file.to_str().unwrap(),
                LIFTED,
                names.join(" ")
            "ANTT_CACHE_DIR",
            "Eq {α} : (A : Type α) → A → A → Type (α + 1)
            "Eq3 : (A : Type 3) → A → A → Type 4
            "the default step limit answers in seconds, not {:?}",
            "{both}"
            &file,
            &format!("{binders} binders"),
            ),
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (the wall clock of another process on a machine that may be busy: a backstop only)
            // test neither reads another build's artifacts nor depends on which test ran first)
            ]),
            _ => format!("{l}\n"),
            both.contains("ResourceLimit")
            both.contains("ResourceLimit")
            format!(
            option_env!("CARGO_TARGET_TMPDIR")
            run(&[
            Some((_, rest)) if rest.starts_with(": ") => format!("abbrev {l}\n"),
            t0.elapsed()
            t0.elapsed() < std::time::Duration::from_secs(300),
        " = Type 0 in Type 1)".repeat(100_000)
        "(let y : ".repeat(100_000),
        "check -j 3 convn10M",
        "check convn10M",
        "check convn10M.antt",
        "nf n10M (surface)",
        "nf n10M",
        "{what}: exit {code:?}
        "{}Type 1{}",
        )
        )
        )
        );
        );
        );
        .args(args)
        .collect()
        .env(
        .expect("running the antt binary");
        .map(|l| match l.split_once(' ') {
        .output()
        .replace(
        .replace("Eq {3} Nat", "Eq3 Nat")
        .replace("refl {3} Nat", "refl3 Nat");
        .unwrap();
        _ => false,
        answered(
        assert!(
        assert!(
        assert!(both.contains(rent), "{both}");
        assert_eq!(code, Some(3), "{both}");
        common::remove_file(&file).ok();
        common::write(
        fine && !stderr.contains("panicked") && !stderr.contains("overflowed"),
        let (code, stdout, stderr) = run(&args);
        let both = format!("{stdout}{stderr}");
        let file = dir.join(format!("lets{binders}.core.antt"));
        let names: Vec<String> = (0..binders).map(|k| format!("y{k}")).collect();
        let rent = "past 512 MiB new values count as steps";
        let t0 = std::time::Instant::now();
        out.status.code(),
        run(&["check", "--step-limit", LIFTED, "-j", "1", conv]),
        run(&["check", "--step-limit", LIFTED, "-j", "3", conv]),
        run(&["check", "--step-limit", LIFTED, sconv]),
        run(&["nf", "--step-limit", LIFTED, prelude, "n10M"]),
        run(&["nf", "--step-limit", LIFTED, sprelude, "n10M"]),
        Some(0) => true,
        Some(3) => {
        String::from_utf8_lossy(&out.stderr).into_owned(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        }
        })
    (
    (text.lines())
    )
    );
    );
    );
    );
    );
    );
    );
    // and under the DEFAULT limit the same at a hundred times the size is the step limit's located refusal
    // comparing n10M with n10Ma: ten million nested successor comparisons
    // helpers start only for surplus ready work that this small file never offers)
    // reading n10M back to its normal form and printing it: ten million nested frames each
    // the prelude alone checks (nothing deep happens until a numeral is compared or printed)
    // the same through the surface language's elaborator (the files agents actually write)
    // within seconds, on both paths — what a user who wrote this by accident gets
    // … and with a pool available (the deep item is still almost surely the calling thread's:
    answered(
    answered(
    answered(
    answered(
    answered(
    assert!(
    assert_eq!(code, Some(0), "{stderr}");
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::write(&conv, format!("{SRC}{CASE}")).unwrap();
    common::write(&prelude, SRC).unwrap();
    common::write(&sconv, surface(&format!("{SRC}{CASE}"))).unwrap();
    common::write(&sprelude, surface(SRC)).unwrap();
    common::write(conv, &larger).unwrap();
    common::write(sconv, surface(&larger)).unwrap();
    for args in [vec!["check", "-j", "1", conv], vec!["check", sconv]] {
    for binders in (200_000..=400_000).step_by(10_000) {
    let (code, _, stderr) = run(&["check", prelude]);
    let (code, stdout, stderr) = run(&["check", sprelude]);
    let (prelude, conv) = (prelude.to_str().unwrap(), conv.to_str().unwrap());
    let (sprelude, sconv) = (dir.join("naturals.antt"), dir.join("convn10M.antt"));
    let (sprelude, sconv) = (sprelude.to_str().unwrap(), sconv.to_str().unwrap());
    let annotation = format!(
    let both = format!("{stdout}{stderr}");
    let conv = dir.join("convn10M.core.antt");
    let dir = std::env::temp_dir().join(format!("antt-deep-lets-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-deep-{}", std::process::id()));
    let fine = match code {
    let larger = format!("{SRC}{CASE}").replace("n1M = mul n10k n100", "n1M = mul n10k n10k");
    let out = Command::new(common::antt_program())
    let prelude = dir.join("naturals.core.antt");
    let text = core
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    std::fs::remove_dir_all(&dir).ok();
    }
    }
    };
";
#[test]
#[test]
--- stderr ---
--- stdout (first 300) ---
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! "deep recursion" message, with an exit status and no "has overflowed its stack" abort
//! (`crates/antt-terms/src/stack.rs`). Which of the two it is depends on how the kernel recurses
//! (conversion run as an explicit machine would pass the comparison) and is deliberately not
//! commit its whole gigabyte — a cost in resident memory this one process pays once instead.
//! fifty-five million kernel steps, which the default of fifty million refuses (by a tenth: a saving
//! files: recursion deeper than the kernel thread's 1 GiB stack — a conversion millions of Church successors deep, the read-back and printing of
//! Kept out of `fixtures/`: the fixture oracles load every fixture four to six times on up to
//! of steps in the kernel can turn that refusal, which the test's end asserts, into an acceptance) — the
//! pinned; the property is that the process answers.
//! right answer for a user, but this test is about the stack, so it must get past the counter.
//! sixteen large-stack threads, and a stack-exhausting program makes each thread that runs it
//! such a numeral — ends either in success or in the item's `[ResourceLimit]` rejection with the
//! The `antt` command does not die of a kernel stack overflow, on core-format or surface
//! The deep runs lift the step limit (`--step-limit`): ten million successor comparisons are some
/// (smalltt's own pair, `n10M` against `n10Mb`, is two towers of `mul` over commuted factors. Since
/// `rejected [ResourceLimit]`; the surface `check` lists it on stdout as `…: ResourceLimit: …`
/// A `let` in the annotation of a `let`, a hundred thousand deep, standing as a type at the end of a
/// A product against a sum: the two never meet as applications of one definition to arguments
/// at the end, that the default step limit refuses a larger one, holds this to being long).
/// conversion decides it near the bottom, at `mul n2 n5` against `mul n5 n2`, it
/// never goes deep.)
/// No step limit to speak of: these runs are meant to reach the stack's.
/// normal form is nested too deep to compute or to print. Each exits 3: antt could not tell.)
/// one level (surface implicits are spelled differently) and each definition is marked `abbrev`, so that it
/// Rust's own panic or overflow lines on stderr. (The core path reports a rejection on stderr as
/// smalltt's conv_eval prelude (bench/cross), cut to the naturals, plus ten-million-deep cases.
/// Success, or the refusal at a resource limit — never a signal, never another error, and never
/// that agree, so both numerals are computed and compared successor by successor (the assertion
/// The same program reads as surface syntax once the level-polymorphic `Eq`/`refl` are fixed at
/// there without passing `infer`, so it has a probe of its own. How many binders bring the stack
/// to its last megabyte depends on the build, so a range of them is tried, in steps narrower than
/// unfolds everywhere, as a definition of a core text does.
/// what that megabyte holds.
/// with the verdict `out-of-stack`; `nf` says `not printed [ResourceLimit]`, and that the
/// Π nest that has used up nearly all the stack. The sort judgment's `let` rule re-enters itself
const CASE: &str = r"
const LIFTED: &str = "1000000000000";
const SRC: &str = include_str!("../../../third_party/smalltt/deep_recursion.core.antt");
convn10M : Eq {3} Nat n10M n10Ma
convn10M = refl {3} Nat n10M
Eq = λ A x y. (P : A → Type α) → P x → P y
Eq3 = λ A x y. (P : A → Type 3) → P x → P y
fn answered(what: &str, (code, stdout, stderr): (Option<i32>, String, String)) {
fn lets_nested_in_annotations_at_the_end_of_the_stack_are_answered_not_aborted() {
fn run(args: &[&str]) -> (Option<i32>, String, String) {
fn surface(core: &str) -> String {
fn ten_million_deep_conversion_and_read_back_are_answered_not_aborted() {
mod common;
refl = λ A x P px. px",
refl {α} : (A : Type α) → (x : A) → Eq {α} A x x
refl3 : (A : Type 3) → (x : A) → Eq3 A x x
refl3 = λ A x P px. px",
use std::process::Command;
{stderr}
{stdout:.300}"
}
}
}
}
}
