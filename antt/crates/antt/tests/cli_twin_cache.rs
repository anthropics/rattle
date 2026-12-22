



















                "{told}: {name}"
                .collect();
                .map(|a| a["name"].as_str().expect("a name"))
                .unwrap_or_else(|| panic!("{told}: {name}"))
                auxiliary.join(" "),
                d["kernel"].to_string(),
                d["name"].as_str().expect("a name").to_string(),
                d["status"].as_str().expect("a status").to_string(),
                d["steps"].to_string(),
                parameters == three,
                row(name)[1] == "admitted",
            "(m : ℕ) (n : ℕ) (w : W n)",
            "(n : ℕ) (w : W n) (m : ℕ) (k : ℕ)",
            "abbrev pub",
            "abbrev pub",
            "abbrev pub",
            "both (both n m) (size w)",
            "suc n",
            "suc n",
            (cold.iter().find(|r| r[0].rsplit('.').next() == Some(name)))
            );
            ]);
            antt.arg("--no-cache");
            assert!(cold.iter().all(|r| r[1] == "admitted"), "{told}: {cold:?}");
            assert_eq!(
            false,
            false,
            let auxiliary = d["auxiliary"].as_array().into_iter().flatten();
            let auxiliary: Vec<&str> = auxiliary
            rows.push([
            serde_json::from_slice(&out.stdout).expect("stdout is JSON");
            three,
            true,
            true,
            true,
            true,
         pub cite : D up\n  cite = mk up\n\n  pub inside : D up → D (suc n)\n  inside x = x\n"
        "{TYPES}mod _ {parameters} where\n  {marks} up : ℕ\n  up = {body}\n\n  \
        (
        (
        (
        ("(n : ℕ) (w : W n)", "abbrev pub", "suc n", true, true),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("src/B.antt", B),
        ("src/C.antt", C),
        ("src/Lib.antt", "pub mod A\npub mod B\npub mod C\n"),
        (three, "abbrev pub", "both n m", true, false),
        (three, "abbrev pub", "let z = suc n in z", false, true),
        (three, "abbrev pub", "suc (suc n)", true, false),
        (three, "abbrev pub", "zero", true, false),
        (three, "pub", "suc n", false, false),
        ),
        ),
        ),
        // abstract: the twin goes
        // all are used: the twin goes
        // no plain shorthand any more, with the same meaning: the twin goes
        // one fewer: none at all
        // one parameter more is kept, under readers that cited the twin at one
        // the block gets a parameter, loses one, and has them in another order
        // the same parameters kept, another body: the abbreviation's own body, `λ n w m. twin n`, does not move
        antt.env("ANTT_CACHE_DIR", dir.join("cache")).arg("report");
        assert_eq!(row("cite")[1], "admitted", "{told}");
        assert_eq!(row("inside")[1] == "admitted", fits, "{told}");
        assert_eq!(twin, has_a_twin, "{told}");
        assert_eq!(warm, cold, "{told}");
        for d in report["declarations"].as_array().expect("declarations") {
        for name in ["whatever-it-is", "far-whatever-it-is"] {
        if !with_the_cache {
        if (parameters, marks, body) == (first.0, first.1, first.2) {
        let (warm, cold) = (rows(&dir, true), rows(&dir, false));
        let mut antt = Command::new(common::antt_program());
        let out = antt.arg(dir.join(file)).output().expect("antt runs");
        let report: serde_json::Value =
        let row = |name: &str| {
        let told = format!("mod _ {parameters}: {marks} up = {body}");
        let twin = row("up")[4].split(' ').any(|a| a.ends_with("up.@abbrev"));
        std::fs::write(dir.join("src/A.antt"), a(parameters, marks, body)).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
        }
        }
        }
        }
        };
    )
    // (each edit: the block's parameters, `up`'s marks and body, whether `up` then has a twin, and whether `inside` is then well typed)
    // (the first form, to which each edit goes back: `up` keeps `n` alone, and every declaration of the three modules is admitted)
    ] {
    ];
    for (file, text) in [
    for (parameters, marks, body, has_a_twin, fits) in std::iter::once(first).chain(steps) {
    for file in ["src/A.antt", "src/B.antt", "src/C.antt"] {
    format!(
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let dir = std::env::temp_dir().join(format!("antt-twin-cache-{}", std::process::id()));
    let edits = [
    let first = (three, "abbrev pub", "suc n", true, true);
    let mut rows = Vec::new();
    let steps = edits.into_iter().flat_map(|edit| [edit, first]);
    let three = "(n : ℕ) (w : W n) (m : ℕ)";
    rows
    std::fs::create_dir_all(dir.join("src")).unwrap();
    }
    }
    }
  mk : (n : ℕ) → D n
  mkW : (n : ℕ) → W n
  suc : ℕ → ℕ
  zero : ℕ
";
";
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! abbreviation has to be looked at again: in its file, in another, and two steps away.
//! An abbreviation's twin and the cache. Which parameters a twin keeps is stored nowhere: a mention from inside the block lists the
//! Here one cache goes through a row of such edits, and after each the report with the cache is held to a report without.
//! question whether the twin's name is taken, a read of the abbreviation's body and one of the twin's interface. So when an edit changes the twin's body or
//! the parameters that it keeps, gives the abbreviation a twin or takes it away, or changes the block's own parameters, whoever mentions the
/// `up` computes to `suc n`; `whatever-it-is` is as long as the block has three parameters.
/// Of each declaration of the three modules: its name, its status, the kernel's record of it, its steps, and the names of its auxiliary definitions.
/// Readers in another module: of `up`, written at three arguments, and of the lemma `cite`, whose type holds the twin. The first two are well typed only if
/// Readers two steps away: they name nothing of `A`'s block.
/// The module `A`: a block over `parameters`, and in it `up`, declared with `marks` and equal to `body`; `cite`, whose type mentions it; and `inside`, which is
/// well typed only if `up` computes to `suc n`.
both _ _ = zero
by-the-lemma a b c = cite a b c
const B: &str = "\
const C: &str = "\
const TYPES: &str = "\
far : D (suc zero)
far = by-the-lemma zero (mkW zero) zero
far-whatever-it-is : ℕ
far-whatever-it-is = forget (whatever-it-is zero (mkW zero) zero)
fn a(parameters: &str, marks: &str, body: &str) -> String {
fn after_each_edit_of_a_twins_abbreviation_the_cache_answers_as_a_check_from_scratch() {
fn rows(dir: &Path, with_the_cache: bool) -> Vec<[String; 5]> {
forget _ = zero
from p.A use ℕ, suc, W, D, up, cite
from p.A use ℕ, zero, suc, W, mkW, D, forget
from p.B use by-the-lemma, whatever-it-is
mod common;
outside a b c x = x
pub both : ℕ → ℕ → ℕ
pub by-the-lemma : (a : ℕ) (b : W a) (c : ℕ) → D (suc a)
pub data D : ℕ → Type 0 where
pub data W : ℕ → Type 0 where
pub data ℕ : Type 0 where
pub forget : {k : ℕ} → D k → ℕ
pub outside : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c) → D (suc a)
pub size : {n : ℕ} → W n → ℕ
pub whatever-it-is : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c)
size _ = zero
use std::path::Path;
use std::process::Command;
whatever-it-is a b c = cite a b c
}
}
}
