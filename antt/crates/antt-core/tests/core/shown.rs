


























                (status, lines.contains("left for last"), shown.to_string())
                let (lines, shown) = said.split_once(" items\n").expect("a count");
                let (status, said) = core(&[&how[..], &["--show", name, input]].concat());
                let how = ["--kernel", kernel, "--allow-axioms", "T.far"];
            "-- it rests on {n}; items that took an answer from native code: 0; axioms: {axioms}\npassed\n"
            "below : E → {}",
            "below",
            "built : Type 0 → \"Prim.⊥\" → {}",
            "built",
            "cases : Sub {} [⊥ ↦ elim B {0}]",
            "cases",
            "chain : Is mid",
            "chain",
            "dead : Sub {} [⊥ ↦ f]",
            "dead",
            "kernels : (A : Type 0) → \"Prim.Equiv\" {0} A A → {}",
            "kernels",
            "levels {α β} : (A : Type α) → R {α} A → Type β → A",
            "levels",
            "round : Sub {} [⊥ ↦ loop 0]",
            "round",
            "sub : Sub {} [Υ υ ↦ record {}]",
            "sub",
            "symbol υ ≤ ⊤\n\n".into(),
            ("0 other items", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("1 other item", "none"),
            ("5 other items", "far"),
            (word, end) if is_named(word) => format!("\"T.{word}\"{end}"),
            .chain("B t f Is yes R S base loop".split(' ')))
            .split(' ')
            _ => it.replace("Prim2.t", "T.u"),
            assert_eq!(said(&folder), (0, true, said(&text).2), "{name}");
            B.into(),
            B.into(),
            bottom.into(),
            circle.into(),
            EQUIV.into(),
            format!("E : Type 1\nE = (A : Type 0) → \"Prim.Equiv\" {{0}} A A → {{}}\n\n{EQUIV}"),
            format!("{B}{IS}{chain}"),
            let said = |input| {
            record.into(),
            };
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]\n\n";
        &["--show", "m.t", &dir.checked("c", &[["m", &text, ""]])],
        &[t],
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("shut", B.into(), "shut : B", ("4 other items", "none")),
        (shown
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        .any(|x| x == it)
        .args(["--allow-axioms", "far", &dir.put("t.core.antt", TEXT)])
        .status();
        .stdout(std::fs::File::create("/dev/full").expect("it opens"))
        0,
        assert_eq!((status, shown), (0, Some(&*expected)), "{said}");
        for name in &names {
        format!(
        let (status, said) = core(&["--allow-axioms", "far", "--show", name, &text]);
        let expected = format!("{before}{statement}\n{}", rests(n, axioms));
        let shown = said.split_once("native code: 0\n\n").map(|it| it.1);
        match it.split_at(it.len() - 1) {
        }
        }
    );
    ] {
    assert_eq!(run.expect("it runs").code(), Some(2));
    dir.put("c/M.oantt", &forged::two_large_bodies("")[0]);
    dir.put("c/T.oantt", file);
    ends(
    for (name, before, statement, (n, axioms)) in [
    for kernel in ["proved", "new"] {
    let (text, folder) = (dir.put("t.core.antt", text), dir.at("c"));
    let bottom = "-- built in\ndata \"Prim.⊥\" : Type 0 where\n\n";
    let chain = "low : B\nlow = t\n\nmid : B\nmid = low\n\n";
    let circle =
    let data = |x| format!("data \"m.{x}\" : Type 0 where\n  \"m.c\" : \"m.{x}\"\n\n");
    let dir = Scratch::new("alike");
    let dir = Scratch::new("as-text");
    let dir = Scratch::new("full");
    let dir = Scratch::new("shown");
    let file = written(&[["T", &text, ""]], Written::OverTheBuiltIn).remove(0);
    let is_named = |it| {
    let names = Vec::from_iter(shown.split(' ').map(|it| format!("T.{it}")));
    let record = "record R {α} (A : Type α) : Type α where\n  it : A\n\n";
    let rests = |n: &str, axioms: &str| {
    let run = std::process::Command::new(env!("CARGO_BIN_EXE_antt-core"))
    let shown = "low mid shut far chain levels sub dead kernels round cases E below built υ";
    let t = "\"m.t\" : (P : \"m.A\" → Type 0) → P \"m.A\".\"m.c\" → {}\n";
    let text = data("A") + &data("B") + t + "\"m.t\" = λ P p. record {}\n";
    let text = dir.put("t.core.antt", TEXT);
    let text = String::from_iter(words);
    let words = TEXT.split_inclusive([' ', '\n', '(', ')', ']']).map(|it| {
    }
    }
    });
    };
    };
  base : S
  f : B
  it : A
  loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ base]
  t : B
  yes : (b : B) → Is b
"#;
"Prim2.t" : {}
"Prim2.t" = record {}
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `--show` prints, whole.
/// A proof that is left for last shows that no body was asked for early.
axiom far : B
below : E → {}
below = λ e. record {}
built : (A : Type 0) → "Prim.⊥" → {}
built = λ A e. record {}
cases : Sub {} [⊥ ↦ elim B {0}]
cases = in_s (record {})
chain : Is mid
chain = the (B → Is mid) (λ x. yes mid) far
const B: &str = "data B : Type 0 where\n  t : B\n  f : B\n\n";
const EQUIV: &str = "-- also mentioned, and defined by the kernel: \"Prim.Equiv\"\n";
const IS: &str = "data Is : B → Type 0 where\n  yes : (b : B) → Is b\n\n";
const TEXT: &str = r#"data B : Type 0 where
data Is : B → Type 0 where
data S : Type 0 where
dead : Sub {} [⊥ ↦ f]
dead = in_s (record {})
E : Type 1
E = (A : Type 0) → "Prim.Equiv" {0} A A → {}
fn a_constructor_whose_name_another_shares_is_shown_with_its_sort() {
fn a_file_is_shown_as_its_text_is() {
fn a_print_that_cannot_be_written_is_no_yes() {
fn a_statement_comes_after_all_that_it_mentions() {
kernels : (A : Type 0) → "Prim.Equiv" {0} A A → {}
kernels = λ A e. record {}
levels = λ A r C. r.it
levels {α β} : (A : Type α) → R {α} A → Type β → A
low : B
low = t
mid : B
mid = low
record R {α} (A : Type α) : Type α where
round : Sub {} [⊥ ↦ loop 0]
round = in_s (record {})
sealed shut : Sub B [Υ υ ↦ mid]
sub : Sub {} [Υ υ ↦ record {}]
sub = in_s (record {})
symbol υ
use super::*;
}
}
}
}
