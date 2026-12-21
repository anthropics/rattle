// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `--memory-limit SIZE` through the built binary: a
//! declaration or core item whose values outgrow SIZE is refused in words that name the flag; SIZE
//! needs its unit, and anything else is a usage error that says what to write; `antt help`
//! describes the flag; and under it the cache is neither read nor written.

mod common;

use antt_terms::store::Limits;
use common::summary;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A directory of this test's own under cargo's target tmp dir, not yet created.
fn fresh(tag: &str) -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-memory-limit-{tag}-{}", common::unique()))
}

fn antt(cache: &Path, args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", cache)
        .args(args)
        .output()
        .expect("antt runs")
}

fn text(o: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

/// The kernel's refusal at a limit of 1 MiB, up to the remedy.
fn refusal_at_1_mib() -> String {
    format!(
        "the task's values outgrew the memory limit (1MiB per task; the default is {}GiB): if the computation is genuinely this large, raise the limit",
        Limits::DEFAULT_MAX_BYTES >> 30
    )
}

/// What the command says after such a refusal: the refusal itself names no flag.
const THE_FLAG: &str = "; `--memory-limit SIZE` sets the memory limit";

/// `big` compares 81,920 spelled as `double x` and as `x + x` (x = 40,960): different heads, equal
/// only as normal forms, so both numerals are built. That and `x`'s normal form each take many
/// times the 1 MiB the tests allow, in a release build's smaller rows too; every other
/// declaration takes a few KiB.
const SURFACE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\nabbrev x : ℕ\nx = double (double (double (double (double (double (double (double (double (double (double (double ten)))))))))))\n\nabbrev big : Id {0} ℕ (double x) (x + x)\nbig = refl\n\nabbrev small : Id {0} ℕ (suc zero + suc zero) (suc (suc zero))\nsmall = refl\n";

/// A declaration whose values outgrow `--memory-limit` is that declaration's located
/// `ResourceLimit` rejection naming the limit and the flag, in the report and in `check`'s text,
/// and the declarations after it are still checked. The same file is accepted under the default
/// limit and under a larger one. The flag is taken before or after FILE, beside `--step-limit`.
#[test]
fn memory_limit_refuses_the_expensive_declaration_only() {
    let dir = fresh("surface");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("m.antt");
    common::write(&file, SURFACE).unwrap();
    let file = file.to_str().unwrap();
    let cache = dir.join("cache");
    // the default limit, and one given in GiB: everything is admitted
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
        let out = antt(&cache, &[&["check"], flags, &[file]].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
    }
    // 1 MiB: `big` is refused at its name, `small` after it is admitted
    let out = antt(&cache, &["report", "--memory-limit", "1MiB", file]);
    assert_eq!(out.status.code(), Some(3), "{:?}", text(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let decls = doc["declarations"].as_array().expect("declarations");
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    assert_eq!(by_name("big")["status"], "rejected");
    let err = &by_name("big")["errors"][0];
    assert_eq!(err["kind"], "ResourceLimit");
    let msg = err["message"].as_str().unwrap();
    assert!(
        msg.contains(&refusal_at_1_mib()) && msg.ends_with(THE_FLAG),
        "{msg}"
    );
    // (the one-line summary is cut to a length: the remedy has to come before the cut)
    let summary = err["summary"].as_str().unwrap();
    assert!(summary.contains("raise the limit"), "{summary}");
    assert_eq!(
        err["span"]["start"],
        serde_json::json!([20, 8]),
        "located at `big`, after its mark"
    );
    for admitted in ["ℕ", "◌+◌", "double", "ten", "x", "small"] {
        assert_eq!(by_name(admitted)["status"], "admitted", "{admitted}");
    }
    // the text front door says the same, wherever the flag stands
    for args in [
        &["check", "--memory-limit", "1MiB", file][..],
        &["check", file, "--memory-limit", "1MiB"][..],
        &[
            "check",
            "--memory-limit",
            "1MiB",
            "--step-limit",
            "10000000",
            file,
        ][..],
        &[
            "check",
            "--step-limit",
            "10000000",
            "--memory-limit",
            "1MiB",
            file,
        ][..],
        &[
            "report",
            "--step-limit",
            "10000000",
            "--memory-limit",
            "1MiB",
            file,
        ][..],
    ] {
        let out = antt(&cache, args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(3), "{args:?}: {stdout}{stderr}");
        assert!(
            stdout.contains(&refusal_at_1_mib()) && stdout.contains(THE_FLAG),
            "{args:?}: {stdout}{stderr}"
        );
    }
    let (stdout, _) = text(&antt(&cache, &["check", "--memory-limit", "1MiB", file]));
    assert!(
        stdout.contains(":20:8: ResourceLimit: ")
            && stdout.contains("in `big`")
            && stdout.contains(&format!(
                "{THE_FLAG} — what to try: docs/slow-checks.md in antt's source tree"
            )),
        "{stdout}"
    );
    // a normal form is a task too: `x` is admitted under 1 MiB (nothing unfolds it), and
    // computing its constructors is what outgrows the limit
    let out = antt(&cache, &["nf", "--memory-limit", "1MiB", file, "x"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        stderr.contains("not printed [ResourceLimit]")
            && stderr.contains(&refusal_at_1_mib())
            && stderr.contains(THE_FLAG),
        "{stdout}{stderr}"
    );
    let out = antt(&cache, &["nf", "--memory-limit", "1GiB", file, "ten"]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    std::fs::remove_dir_all(&dir).ok();
}

/// `antt check DIR` hands the limit to its libraries' sessions: the same module, in a project, is
/// refused at 1 MiB in the same words and accepted at 1 GiB.
#[test]
fn memory_limit_reaches_a_project_s_modules() {
    let dir = fresh("project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"lib"}"#).unwrap();
    common::write(dir.join("src/M.antt"), SURFACE).unwrap();
    let cache = dir.join("cache");
    let project = dir.to_str().unwrap();
    let out = antt(&cache, &["check", "--memory-limit", "1GiB", project]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    let out = antt(&cache, &["check", "--memory-limit", "1MiB", project]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        format!("{stdout}{stderr}").contains(&refusal_at_1_mib()),
        "{stdout}{stderr}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// Church numerals in the core format. `big` compares 100 × 1,000 with 500 × 200: one head whose
/// arguments are not convertible pair by pair, and that share no factor's comparison, so
/// both are built, many times 1 MiB of values in any build. Every other item takes a few KiB.
const CORE: &str = "Nat : Type 3\nNat = (N : Type 2) → (N → N) → N → N\nmul : Nat → Nat → Nat\nmul = λ a b N s z. a N (b N s) z\nEq {α} : (A : Type α) → A → A → Type (α + 1)\nEq = λ A x y. (P : A → Type α) → P x → P y\nrefl {α} : (A : Type α) → (x : A) → Eq {α} A x x\nrefl = λ A x P px. px\nn2 : Nat\nn2 = λ N s z. s (s z)\nn5 : Nat\nn5 = λ N s z. s (s (s (s (s z))))\nn10 : Nat\nn10 = mul n2 n5\nn100 : Nat\nn100 = mul n10 n10\nn1k : Nat\nn1k = mul n10 n100\nn100k : Nat\nn100k = mul n100 n1k\nn100kb : Nat\nn100kb = mul (mul n5 n100) (mul n2 n100)\nbig : Eq {3} Nat n100k n100kb\nbig = refl {3} Nat n100k\n";

/// The same for a core-format file, under `check` and `print`: the item that outgrows the limit is
/// refused in the same words, and the file is accepted at the default and at 1 GiB. So is `nf` of
/// a numeral, which has to be built whatever conversion does.
#[test]
fn memory_limit_applies_to_a_core_file_s_items() {
    let dir = fresh("core");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("c.core.antt");
    common::write(&file, CORE).unwrap();
    let file = file.to_str().unwrap();
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
        let out = antt(&dir, &[&["check"], flags, &[file]].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
    }
    for cmd in ["check", "print"] {
        let out = antt(&dir, &[cmd, "--memory-limit", "1MiB", file]);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(3), "{cmd}: {stdout}{stderr}");
        assert!(
            stderr.contains(&format!("in the check of `big`: {}", refusal_at_1_mib()))
                && stderr.contains(THE_FLAG)
                && stderr.contains("rejected [ResourceLimit]"),
            "{cmd}: {stdout}{stderr}"
        );
    }
    // (without `big`, at which a core file's check would stop)
    let numerals = dir.join("n.core.antt");
    common::write(&numerals, CORE.split("big : ").next().unwrap()).unwrap();
    let numerals = numerals.to_str().unwrap();
    let out = antt(&dir, &["nf", "--memory-limit", "1MiB", numerals, "n100k"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        stderr.contains(&refusal_at_1_mib())
            && stderr.contains(THE_FLAG)
            && stderr.contains("not printed [ResourceLimit]"),
        "{stdout}{stderr}"
    );
    let out = antt(&dir, &["nf", "--memory-limit", "1GiB", numerals, "n10"]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    std::fs::remove_dir_all(&dir).ok();
}

/// SIZE is a positive whole number with its unit, in the argument after the flag. Anything else
