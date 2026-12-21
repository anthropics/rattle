

















                    "let {x}{n} : Bits → Type 0 = λ u. Two ({x}{p} (o u)) ({x}{p} (i u)) in ",
                    p = n - 1
                "--memory-limit",
                "--memory-limit",
                "1GiB",
                "2GiB",
                "{THE_FLAG} — what to try: docs/slow-checks.md in antt's source tree"
                && stderr.contains("rejected [ResourceLimit]"),
                && stderr.contains(THE_FLAG)
                )
                cmd,
                file,
                format!(
                let bytes = std::fs::read(&p).expect("readable");
                out.push((p, bytes));
                todo.push(p);
            "",
            "+16GiB",
            "--memory-limit",
            "--memory-limit",
            "--memory-limit",
            "--memory-limit",
            "--process-memory",
            "--step-limit",
            "--step-limit",
            "--step-limit",
            "--step-limit",
            "-16GiB",
            "0GiB",
            "0MiB",
            "0x10GiB",
            "1.5GiB",
            "10000000",
            "10000000",
            "10000000",
            "1000000000",
            "16 GiB",
            "16",
            "16G",
            "16GB",
            "16gib",
            "16KiB",
            "16TiB",
            "17179869184GiB",
            "1MiB",
            "1MiB",
            "1MiB",
            "256MiB",
            "640MiB",
            "8589934592",
            "99999999999999999999GiB",
            "antt: --memory-limit given twice",
            "check",
            "check",
            "GiB",
            "lots",
            "report",
            "report",
            "{args:?}: {stdout}{stderr}"
            "{cmd}: {stdout}{stderr}"
            && help.contains("MiB or GiB: 16GiB, 512MiB"),
            && help.contains(&format!("(default {};", Limits::DEFAULT_MAX_STEPS))
            && help.contains(&format!("(default {}GiB)", Limits::DEFAULT_MAX_BYTES >> 30))
            && stderr.contains("not printed [ResourceLimit]"),
            && stderr.contains(&refusal_at_1_mib())
            && stderr.contains(THE_FLAG)
            && stderr.contains(THE_FLAG),
            && stdout.contains("in `big`")
            && stdout.contains(&format!(
            &[
            &[cmd, "--memory-limit", "--no-cache", "16GiB", file],
            &says_what_to_write,
            )),
            .collect()
            .collect()
            .map(|m| m["origin"].to_string())
            .map(|n| {
            // 2³⁴ GiB is 2⁶⁴ bytes
            ],
            file,
            file,
            file,
            file.to_str().unwrap(),
            if p.is_dir() {
            let p = e.path();
            refused(&[cmd, "--memory-limit", bad, file], &says_what_to_write);
            stderr.contains(&format!("in the check of `big`: {}", refusal_at_1_mib()))
            stdout.contains(&refusal_at_1_mib()) && stdout.contains(THE_FLAG),
            }
            } else {
            })
         abbrev after : ℕ\nafter = zero\n",
         abbrev at : ℕ → Bits → Bits\nat zero u = e\nat (suc n) u = u\n\ndata C : Bits → Type 0 where\n\n\
         abbrev t : ℕ\nt = let k : ℕ = _ in let A0 : Bits → Type 0 = λ u. C (at k u) in {}\
         data EqT (X : Type 0) : Type 0 → Type 1 where\n  reflT : EqT X X\n\n\
         data Two (A : Type 0) (B : Type 0) : Type 0 where\n\n\
         let B0 : Bits → Type 0 = λ u. C u in {}let w : EqT (A24 e) (B24 e) = reflT in zero\n\n\
        "antt: --memory-limit given twice",
        "antt: --memory-limit takes a positive whole number with its unit, MiB or GiB, as the next argument: `--memory-limit 16GiB` (the default is {}GiB)",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bits : Type 0 where\n  e : Bits\n  o : Bits → Bits\n  i : Bits → Bits\n\n\
        "located at `big`, after its mark"
        "the task's values outgrew the memory limit (1MiB per task; the default is {}GiB): if the computation is genuinely this large, raise the limit",
        "{help}"
        "{msg}"
        "{msg}"
        "{stdout}"
        "{stdout}{stderr}"
        "{stdout}{stderr}"
        "{stdout}{stderr}"
        &[
        &[
        &[
        &[
        &["check", "--memory-limit", "1MiB", file][..],
        &["check", file, "--memory-limit", "1MiB"][..],
        &["fmt", "--memory-limit", "1GiB", "--check", file][..],
        &["info", "--memory-limit", "1GiB", &format!("{file}:1:1")][..],
        &["lsp", "--memory-limit", "1GiB"][..],
        &["nf", "--memory-limit", "1GiB", file, "--memory-limit"],
        &["type", "--memory-limit", "17592186044415MiB", file, "ten"],
        &dir,
        &dir.join("cache"),
        (1..=24)
        (doc["modules"].as_array().expect("modules").iter())
        );
        );
        );
        );
        .args(args)
        .env("ANTT_CACHE_DIR", cache)
        .expect("antt runs")
        .join(format!("antt-test-memory-limit-{tag}-{}", common::unique()))
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        // (what the limit does not see would fill the process first)
        // SIZE left out, joined on with `=`, or parted from the flag by a switch
        ] {
        ],
        ][..],
        ][..],
        ][..],
        assert!(
        assert!(
        assert!(stdout.is_empty(), "{args:?}: {stdout}");
        assert_eq!(by_name(admitted)["status"], "admitted", "{admitted}");
        assert_eq!(checked(flags), all, "{flags:?}");
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {stderr}");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stdout}{stderr}");
        assert_eq!(out.status.code(), Some(3), "{args:?}: {stdout}{stderr}");
        assert_eq!(out.status.code(), Some(3), "{cmd}: {stdout}{stderr}");
        assert_eq!(stderr.trim_end(), words, "{args:?}");
        err["span"]["start"],
        for bad in [
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
        format!("{stdout}{stderr}").contains(&refusal_at_1_mib()),
        help.contains("--step-limit N, --memory-limit SIZE: ")
        let (_, stderr) = text(&out);
        let (stdout, stderr) = text(&out);
        let (stdout, stderr) = text(&out);
        let (stdout, stderr) = text(&out);
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON");
        let out = antt(&cache, &[&["check"], flags, &[file]].concat());
        let out = antt(&cache, &[&["check"], flags, &[stdlib]].concat());
        let out = antt(&cache, &[&["report"], flags, &[&hlevel]].concat());
        let out = antt(&cache, args);
        let out = antt(&dir, &[&["check"], flags, &[file]].concat());
        let out = antt(&dir, &[cmd, "--memory-limit", "1MiB", file]);
        let out = antt(&dir, args);
        let out = antt(&dir, args);
        lets("A"),
        lets("B")
        Limits::DEFAULT_MAX_BYTES >> 30
        Limits::DEFAULT_MAX_BYTES >> 30
        msg.contains("outgrew the memory limit (256MiB per task"),
        msg.contains(&refusal_at_1_mib()) && msg.ends_with(THE_FLAG),
        refused(
        refused(
        refused(&[cmd, "--memory-limit", "16", file], &says_what_to_write);
        refused(&[cmd, "--memory-limit", file], &says_what_to_write);
        refused(&[cmd, "--memory-limit=16GiB", file], &says_what_to_write);
        refused(&[cmd, file, "--memory-limit"], &says_what_to_write);
        serde_json::json!([20, 8]),
        stderr.contains("not printed [ResourceLimit]")
        stderr.contains(&refusal_at_1_mib())
        stdout.contains(":20:8: ResourceLimit: ")
        String::from_utf8_lossy(&o.stderr).into_owned(),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        summary(&stderr)
        }
        }
    (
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
    // (`report` reads its arguments in one place, the other five commands in another)
    // (the one-line summary is cut to a length: the remedy has to come before the cut)
    // (without `big`, at which a core file's check would stop)
    // 1 MiB: `big` is refused at its name, `small` after it is admitted
    // a normal form is a task too: `x` is admitted under 1 MiB (nothing unfolds it), and
    // a single file's imports likewise
    // check, print, nf, type, report of a file and of a folder, and interface
    // computing its constructors is what outgrows the limit
    // info, lsp and fmt do not take the flag
    // the default limit, and one given in GiB: everything is admitted
    // the largest SIZE there is, one MiB short of 2⁶⁴ bytes, is taken
    // the text front door says the same, wherever the flag stands
    ] {
    ] {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!plain.is_empty() && plain != off, "{plain:?}");
    assert!(files_under(&cache).len() >= modules);
    assert!(Limits::DEFAULT_MAX_BYTES.is_multiple_of(1 << 30));
    assert!(modules > 1 && loaded == 0 && admitted > 0);
    assert!(summary.contains("raise the limit"), "{summary}");
    assert_eq!(
    assert_eq!(by_name("after")["status"], "admitted");
    assert_eq!(by_name("big")["status"], "rejected");
    assert_eq!(checked(&[]), all);
    assert_eq!(checked(FOUR), all);
    assert_eq!(checked(TWO), (modules, 0, admitted));
    assert_eq!(err["kind"], "ResourceLimit");
    assert_eq!(err["kind"], "ResourceLimit");
    assert_eq!(help.matches("[--memory-limit SIZE]").count(), 7, "{help}");
    assert_eq!(limited, plain);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(3), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(3), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    Command::new(common::antt_program())
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::write(&file, CORE).unwrap();
    common::write(&file, src).unwrap();
    common::write(&file, SURFACE).unwrap();
    common::write(&file, SURFACE).unwrap();
    common::write(&numerals, CORE.split("big : ").next().unwrap()).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"lib"}"#).unwrap();
    common::write(dir.join("src/M.antt"), SURFACE).unwrap();
    const FOUR: &[&str] = &["--memory-limit", "4GiB"];
    const TWO: &[&str] = &["--memory-limit", "2GiB"];
    for admitted in ["ℕ", "◌+◌", "double", "ten", "x", "small"] {
    for args in [
    for args in [
    for cmd in ["check", "print"] {
    for cmd in ["check", "report", "nf", "type", "print"] {
    for cmd in ["check", "report"] {
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
    for flags in [TWO, FOUR, &[]] {
    format!(
    let (help, _) = text(&out);
    let (modules, loaded, admitted) = checked(FOUR);
    let (plain, limited, off) = (origins(&[]), origins(TWO), origins(&["--no-cache"]));
    let (stdout, _) = text(&antt(&cache, &["check", "--memory-limit", "1MiB", file]));
    let (stdout, stderr) = text(&out);
    let (stdout, stderr) = text(&out);
    let (stdout, stderr) = text(&out);
    let _ = std::fs::remove_dir_all(&cache);
    let all = (modules, modules, admitted);
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = fresh("cache");
    let checked = |flags: &[&str]| {
    let decls = doc["declarations"].as_array().expect("declarations");
    let decls = doc["declarations"].as_array().expect("declarations");
    let dir = fresh("core");
    let dir = fresh("posted");
    let dir = fresh("project");
    let dir = fresh("surface");
    let dir = fresh("usage");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let err = &by_name("big")["errors"][0];
    let err = &by_name("t")["errors"][0];
    let file = dir.join("c.core.antt");
    let file = dir.join("m.antt");
    let file = dir.join("m.antt");
    let file = dir.join("m.antt");
    let file = file.to_str().unwrap();
    let file = file.to_str().unwrap();
    let file = file.to_str().unwrap();
    let hlevel = format!("{stdlib}/src/HLevel.antt");
    let lets = |x: &str| -> String {
    let msg = err["message"].as_str().unwrap();
    let msg = err["message"].as_str().unwrap();
    let mut out = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    let numerals = dir.join("n.core.antt");
    let numerals = numerals.to_str().unwrap();
    let origins = |flags: &[&str]| -> Vec<String> {
    let out = antt(
    let out = antt(
    let out = antt(&cache, &["check", "--memory-limit", "1GiB", project]);
    let out = antt(&cache, &["check", "--memory-limit", "1MiB", project]);
    let out = antt(&cache, &["nf", "--memory-limit", "1GiB", file, "ten"]);
    let out = antt(&cache, &["nf", "--memory-limit", "1MiB", file, "x"]);
    let out = antt(&cache, &["report", "--memory-limit", "1MiB", file]);
    let out = antt(&dir, &["nf", "--memory-limit", "1GiB", numerals, "n10"]);
    let out = antt(&dir, &["nf", "--memory-limit", "1MiB", numerals, "n100k"]);
    let out = antt(&fresh("help"), &["help"]);
    let project = dir.to_str().unwrap();
    let refused = |args: &[&str], words: &str| {
    let says_what_to_write = format!(
    let src = format!(
    let stdlib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let stdlib = stdlib.to_str().unwrap();
    let summary = err["summary"].as_str().unwrap();
    option_env!("CARGO_TARGET_TMPDIR")
    out
    out.sort();
    refused(
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    std::fs::remove_dir_all(&dir).ok();
    std::fs::remove_dir_all(&dir).ok();
    std::fs::remove_dir_all(&dir).ok();
    while let Some(d) = todo.pop() {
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
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `--memory-limit SIZE` through the built binary: a
//! declaration or core item whose values outgrow SIZE is refused in words that name the flag; SIZE
//! describes the flag; and under it the cache is neither read nor written.
//! needs its unit, and anything else is a usage error that says what to write; `antt help`
/// `--memory-limit` leaves the cache on (docs/packaging.md §4.3a): a run under a
/// `antt check DIR` hands the limit to its libraries' sessions: the same module, in a project, is
/// `antt help` names the flag on every command that takes it and says what SIZE is; the defaults
/// `big` compares 81,920 spelled as `double x` and as `x + x` (x = 40,960): different heads, equal
/// `ResourceLimit` rejection naming the limit and the flag, in the report and in `check`'s text,
/// A comparison that must wait is kept in the elaborator's own list, and to post one costs few steps. Here two types of 2²⁴ leaves each are compared part by part, and at every leaf
/// A declaration whose values outgrow `--memory-limit` is that declaration's located
/// A directory of this test's own under cargo's target tmp dir, not yet created.
/// a numeral, which has to be built whatever conversion does.
/// and the declarations after it are still checked. The same file is accepted under the default
/// another pair waits for the blank `k`. The list's growth counts against the task's memory.
/// arguments are not convertible pair by pair, and that share no factor's comparison, so
/// both are built, many times 1 MiB of values in any build. Every other item takes a few KiB.
/// checked. The commands that check nothing under limits of the user's do not take the flag.
/// Church numerals in the core format. `big` compares 100 × 1,000 with 500 × 200: one head whose
/// declaration takes a few KiB.
/// Every file under `dir` with its bytes, sorted by path; empty if there is no such directory.
/// is a usage error (exit 2) that says what to write, and so is the flag given twice; nothing is
/// it states for the two limits are the kernel's.
/// limit and under a larger one. The flag is taken before or after FILE, beside `--step-limit`.
/// only as normal forms, so both numerals are built. That and `x`'s normal form each take many
/// refused at 1 MiB in the same words and accepted at 1 GiB.
/// refused in the same words, and the file is accepted at the default and at 1 GiB. So is `nf` of
/// SIZE is a positive whole number with its unit, in the argument after the flag. Anything else
/// smaller limit than the default fills it and the next loads every module;
/// so does a plain run, whose limit is above what the files state. A run
/// that serve all three.
/// The kernel's refusal at a limit of 1 MiB, up to the remedy.
/// The same for a core-format file, under `check` and `print`: the item that outgrows the limit is
/// times the 1 MiB the tests allow, in a release build's smaller rows too; every other
/// under a still smaller limit passes the files over, elaborates the modules, and leaves files
/// What the command says after such a refusal: the refusal itself names no flag.
const CORE: &str = "Nat : Type 3\nNat = (N : Type 2) → (N → N) → N → N\nmul : Nat → Nat → Nat\nmul = λ a b N s z. a N (b N s) z\nEq {α} : (A : Type α) → A → A → Type (α + 1)\nEq = λ A x y. (P : A → Type α) → P x → P y\nrefl {α} : (A : Type α) → (x : A) → Eq {α} A x x\nrefl = λ A x P px. px\nn2 : Nat\nn2 = λ N s z. s (s z)\nn5 : Nat\nn5 = λ N s z. s (s (s (s (s z))))\nn10 : Nat\nn10 = mul n2 n5\nn100 : Nat\nn100 = mul n10 n10\nn1k : Nat\nn1k = mul n10 n100\nn100k : Nat\nn100k = mul n100 n1k\nn100kb : Nat\nn100kb = mul (mul n5 n100) (mul n2 n100)\nbig : Eq {3} Nat n100k n100kb\nbig = refl {3} Nat n100k\n";
const SURFACE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\nabbrev x : ℕ\nx = double (double (double (double (double (double (double (double (double (double (double (double ten)))))))))))\n\nabbrev big : Id {0} ℕ (double x) (x + x)\nbig = refl\n\nabbrev small : Id {0} ℕ (suc zero + suc zero) (suc (suc zero))\nsmall = refl\n";
const THE_FLAG: &str = "; `--memory-limit SIZE` sets the memory limit";
fn a_malformed_memory_limit_is_a_usage_error_that_says_what_to_write() {
fn a_memory_limit_leaves_the_cache_on() {
fn antt(cache: &Path, args: &[&str]) -> Output {
fn files_under(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
fn fresh(tag: &str) -> PathBuf {
fn help_describes_the_flag() {
fn memory_limit_applies_to_a_core_file_s_items() {
fn memory_limit_reaches_a_project_s_modules() {
fn memory_limit_refuses_the_expensive_declaration_only() {
fn refusal_at_1_mib() -> String {
fn text(o: &Output) -> (String, String) {
fn what_the_elaborator_posts_counts_against_the_memory_limit() {
mod common;
use antt_terms::store::Limits;
use common::summary;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
