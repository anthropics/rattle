










            ["l.Base", BASE, ""],
            ["l.Lemma", lemma, ""],
            ["l.Low", &low, ""],
            ["l.Mid", MID, ""],
            ["l.Top", top, ""],
            dir.put(&format!("{folder}/l.{m}.oantt"), bytes);
            let bytes = std::fs::read(format!("{state}/l.{m}.oantt")).expect("it is there");
        ];
        assert!(!core(&args).1.contains("l.Top.bad\" :"));
        dir.at(folder)
        dir.checked(tag, &all)
        ends(&args, 1, &["l.Lemma.oantt", "of `l.Lemma.it"]);
        for (m, state) in files {
        format!("axiom {stated}"),
        format!("{stated}\"l.Lemma.it\" = record {{}}\n"),
        let all = [
        let args = [&["--show", "l.Top.bad"], inputs].concat();
        let files = [base, low, ("Lemma", &old), ("Mid", mid), top];
        let low = format!("\"l.Low.x\" : \"l.Base.N\"\n\"l.Low.x\" = {x}\n");
        refused(&[&lay(folder, &files)]);
        state("new", "\"l.Base.s\" \"l.Base.z\"", &assumed, BAD),
        state("old", "\"l.Base.z\"", &proved, ""),
        }
    );
    [
    ]
    ends(&[&new], 1, &["does not name them: \"l.Lemma.it\""]);
    ends(&[&old], 0, &[]);
    for (folder, mid) in [("one-step", &new), ("two-steps", &old)] {
    let (base, low, top) = (("Base", &new), ("Low", &new), ("Top", &new));
    let (proved, assumed) = (
    let [old, new] = two_states(&dir);
    let above = [("Lemma", &old), ("Mid", &old), top];
    let dir = Scratch::new("mixed");
    let lay = |folder: &str, files: &[(&str, &String)]| {
    let refused = |inputs: &[&str]| {
    let state = |tag: &str, x: &str, lemma: &str, top: &str| {
    let stated = "\"l.Lemma.it\" : \"l.Base.IsZ\" \"l.Low.x\"\n";
    refused(&[&lay("below", &[base, low]), &lay("above", &above)]);
    }
    };
    };
    };
  "l.Base.s" : "l.Base.N" → "l.Base.N"
  "l.Base.z" : "l.Base.N"
"#;
"#;
"#;
"l.Base.apart" : (n : "l.Base.N") → "l.Base.IsZ" n → "l.Base.NotZ" n → "Prim.⊥"
"l.Base.apart" = elim "l.Base.N" {0} (λ n. "l.Base.IsZ" n → "l.Base.NotZ" n → "Prim.⊥") (λ p q. q) (λ n h p q. p)
"l.Base.IsZ" : "l.Base.N" → Type 0
"l.Base.IsZ" = elim "l.Base.N" {1} (λ n. Type 0) {} (λ n h. "Prim.⊥")
"l.Base.NotZ" : "l.Base.N" → Type 0
"l.Base.NotZ" = elim "l.Base.N" {1} (λ n. Type 0) "Prim.⊥" (λ n h. {})
"l.Mid.again" = "l.Lemma.it"
"l.Top.bad" = "l.Base.apart" "l.Low.x" "l.Lemma.it" record {}
"l.Top.worse" : "Prim.⊥"
"l.Top.worse" = "l.Base.apart" "l.Low.x" "l.Mid.again" record {}
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The shape that four faults of the cache share: sound files of two states of one project, over which a false statement passed.
/// The files of the state in which `x` is `z` and the lemma is proved, and of that in which `x` is `s z`, the lemma is an axiom and `bad` follows.
const BAD: &str = r#""l.Top.bad" : "Prim.⊥"
const BASE: &str = r#"data "l.Base.N" : Type 0 where
const MID: &str = r#""l.Mid.again" : "l.Base.IsZ" "l.Low.x"
fn files_of_two_states_do_not_prove_false() {
fn two_states(dir: &Scratch) -> [String; 2] {
use super::*;
}
}
