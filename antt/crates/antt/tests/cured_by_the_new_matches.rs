



























            "abbrev pub g : S → B\ng = λ x. elim x as (λ _. B) (λ _. B) [ p ↦ b0 | cons (t → h) ↦ h | {last} ↦ b1 ]\n"
            ("A.antt", text),
            ("Lib.antt", "pub mod M\nmod A\n"),
            ("M.antt", BLOCK),
            .collect()
            .iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
        "goal",
        "Lib.antt",
        "{NAT}data L : Type 0 where
        "{NAT}infixl 6 ◌+◌
        "{NAT}record Pn : Type 0 where
        "{two_down:?}"
        &["--allow-holes"],
        &[("Lib.antt", &text)],
        ("k3", ["nil as p", "nil2 as p"]),
        ("k4", ["nil2 as p", "nil as p"]),
        );
        .arg("--no-cache")
        .arg(dir.join(file))
        .args(after)
        .args(args)
        .collect();
        .expect("antt runs");
        .expect("the declaration is reported")
        .find(|d| d["name"].as_str().unwrap().rsplit('.').next() == Some(name))
        .join(format!("cured-by-matches-{tag}-{}", std::process::id()));
        .map(|(name, text)| (name.to_owned(), text.to_owned()))
        .map(|line| format!("from lib.M use {line}\n"))
        .output()
        .to_vec()
        [
        ]
        assert!(ok, "{text}");
        assert_eq!(kind(tag, named, &lines, "nil2"), "CannotInfer");
        files
        let (ok, text) = antt(tag, &borrowed(&files), &["print"], "A.antt", &["f"]);
        let body = format!(
        let files = project(&over_the_block("B, b0, b1, S, cons", lines, one_motive));
        let files = project(&over_the_block(always, lines, &body));
        refusal(&report(tag, &borrowed(&files), &[], "A.antt"), "g").0
        std::fs::write(dir.join(name), text).unwrap();
        text
        two_down.1.contains("uses the result of a recursive call"),
    (out.status.success(), String::from_utf8(out.stdout).unwrap())
    (report["declarations"].as_array().unwrap().iter())
    (text("kind"), text("message"))
    );
    );
    );
    );
    );
    // a goal that does compute shows what it computes to
    // a motive for each type: the same refusal in both orders
    // one motive: the same term in both orders
    ] {
    after: &[&str],
    args: &[&str],
    assert!(
    assert!(control.get("computed").is_some(), "{control}");
    assert!(control.to_string().contains("P c"), "{control}");
    assert!(first.contains("elim"), "{first}");
    assert!(goal["computed"].is_null(), "{goal}");
    assert_eq!(first, printed("p2", &["nil2 as nil", "nil"]));
    assert_eq!(goal["goal"]["glued"], "P (stars (cons c (squeeze g)))");
    assert_eq!(kind("k1", base, &one_way, "q"), "CannotInfer");
    assert_eq!(kind("k2", base, &other_way, "q"), "CannotInfer");
    assert_eq!(numbered.0, "ExpectedRecord");
    assert_eq!(numbered.0, named.0);
    assert_eq!(numbered.1.replace("`Pn`", "`Px`"), named.1);
    assert_eq!(two_down, one_down);
    cons : T → S
    file: &str,
    files: &[(&str, &str)],
    fn borrowed(files: &[(String, String)]) -> Vec<(&str, &str)> {
    for (name, text) in files {
    for (tag, lines) in [
    format!("from lib.M use {always}\n{lines}\n{body}")
    let (numbered, named) = (refusal(&report, "h"), refusal(&report, "k"));
    let (two_down, one_down) = (refusal(&report, "t"), refusal(&report, "u"));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let args: Vec<&str> = ["report"].iter().chain(flags).copied().collect();
    let base = "B, b0, b1, S, cons";
    let control = &declaration(&report, "control")["goals"][0];
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
    let error = &declaration(report, name)["errors"][0];
    let first = printed("p1", &["nil", "nil2 as nil"]);
    let goal = &declaration(&report, "goal")["goals"][0];
    let kind = |tag: &str, always: &str, lines: &[&str], last: &str| {
    let lines: String = (lines.iter())
    let named = "B, b0, b1, S, cons, nil2";
    let one_motive = "abbrev pub f : S → B\nf = λ x. elim x [ nil ↦ b0 | cons t ↦ b1 ]\n";
    let one_way = ["nil as p", "nil2 as p", "nil2 as q", "nil as q"];
    let other_way = ["nil2 as p", "nil as p", "nil as q", "nil2 as q"];
    let out = Command::new(common::antt_program())
    let printed = |tag: &str, lines: &[&str]| {
    let project = r#"{ "name": "lib", "src": "." }"#;
    let project = |text: &str| -> Vec<(String, String)> {
    let report = report(
    let report = report("tuple", &[("Lib.antt", &text)], &[], "Lib.antt");
    let report = report("unfold", &[("Lib.antt", &text)], &[], "Lib.antt");
    let text = format!(
    let text = format!(
    let text = format!(
    let text = |key: &str| error[key].as_str().unwrap().to_owned();
    nil : S
    nil2 : T
    serde_json::from_str(&antt(tag, files, &args, file, &[]).1).expect("a report")
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    tag: &str,
    }
    }
    }
    };
    };
    };
  0 : ℕ
  1 : ℕ
  b0 : B
  b1 : B
  c : (a : ℕ) → Fn (record {{ 0 = a ; 1 = a }})
  cons : ℕ → L → L
  d : (a : ℕ) → Fx (record {{ x = a ; y = a }})
  nil : L
  p : (n : ℕ) → P n
  pub data S : Type 0 where
  pub data T : Type 0 where
  x : ℕ
  y : ℕ
"
"
"
";
#[test]
#[test]
#[test]
#[test]
) -> (bool, String) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Four faults that the compiler of matches cured, held through the built binary.
/// `tag` names the folder, so each call has its own: the tests run in parallel.
/// A known fault: at a record with numbered fields the refusal was in poorer words than at one with named fields.
/// A known fault: the call two constructors down got a vaguer refusal than the call one down.
/// A known fault: the goal had a computed form that wrote the inner match out as a raw `elim`, and said no more than the stated type.
/// A known fault: where one name stood for two constructors of a `mutual` block, the order of the `use` lines moved a term and a verdict.
/// A module with `from lib.M use always`, then a `use` line for each of `lines` in that order, then `body`.
/// Runs `antt args… --no-cache file after…` in a fresh project of one library, `lib`, that holds `files`: whether it exits 0, and its standard output.
/// The kind and the words of the first error of `name`.
abbrev stars : L → ℕ
const BLOCK: &str = "\
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
control : (c : ℕ) → P (stars (cons c nil))
control c = ?
data Fn : Pn → Type 0 where
data Fx : Px → Type 0 where
data P : ℕ → Type 0 where
fn a_goal_at_a_match_two_deep_that_fired_once_has_no_raw_computed_form() {
fn a_tuple_pattern_at_an_index_of_a_record_is_refused_alike_whatever_the_fields_are_called() {
fn an_unfold_over_a_recursive_call_gets_one_refusal_however_deep_the_call() {
fn antt(
fn declaration<'r>(report: &'r serde_json::Value, name: &str) -> &'r serde_json::Value {
fn one_name_for_two_constructors_of_a_block_fares_alike_in_both_orders_of_the_use_lines() {
fn over_the_block(always: &str, lines: &[&str], body: &str) -> String {
fn refusal(report: &serde_json::Value, name: &str) -> (String, String) {
fn report(tag: &str, files: &[(&str, &str)], flags: &[&str], file: &str) -> serde_json::Value {
goal : (c : ℕ) (g : L) → P (stars (cons c (squeeze g)))
goal c g = ?
h : {{v : Pn}} → Fn v → ℕ
h {{v = (p, _)}} (c a) = p
k : {{v : Px}} → Fx v → ℕ
k {{v = (p, _)}} (d a) = p
mod common;
mutual
pub data B : Type 0 where
record Px : Type 0 where
squeeze : L → L
squeeze g = g
stars (cons c (cons d g)) = suc (stars (cons d g))
stars (cons c nil) = c
stars nil = zero
suc n + m = suc (n + m)
t (suc (suc n)) = unfold ◌+◌ in (zero + t n)
t (suc zero) = zero
t : ℕ → ℕ
t zero = zero
u (suc n) = unfold ◌+◌ in (zero + u n)
u : ℕ → ℕ
u zero = zero
use std::path::PathBuf;
use std::process::Command;
zero + m = m
}
}
}
}
}
}
}
}
}
◌+◌ : ℕ → ℕ → ℕ
