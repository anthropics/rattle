// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `omega` says when it proves nothing (spec §4.13, "`omega L`"), through the built binary, over the real
//! libraries. What it proves stands in `lib/native/src/OmegaExamples.antt`, which is checked with its library.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const HEAD: &str = "\
from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌^◌, ◌≤◌, ◌<◌
from std.Path use ◌≡◌
from std.Logic use ◌≢◌
from Prim.Native.Nat.Arith use arith

";

/// `antt check` of a file with `HEAD` and `text`, in a project of its own beside the libraries: what it printed.
fn check(tag: &str, text: &str) -> String {
    check_beside(tag, None, text)
}

/// [`check`], with a module `Other` of the text `other` beside the file.
fn check_beside(tag: &str, other: Option<&str>, text: &str) -> String {
    let out = run("check", tag, other, text);
    // (a long message is broken into lines: the words are what is held)
    let printed =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    printed.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `antt {command}` of a file with `HEAD` and `text`, in a project of its own beside the libraries, with `other` as [`check_beside`] has it.
fn run(command: &str, tag: &str, other: Option<&str>, text: &str) -> std::process::Output {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    // (two tests may use one tag at the same time)
    let test = std::thread::current().id();
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("omega-{tag}-{test:?}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let at = |p: &str| root.join(p).display().to_string();
    let project = format!(
        r#"{{ "name": "scratch", "src": ".", "native-extensions": ["nat"],
  "mounts": {{ "native": "{}", "std": "{}" }} }}"#,
        at("lib/native"),
        at("lib"),
    );
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    let file = match other {
        None => "Lib.antt",
        Some(other) => {
            std::fs::write(dir.join("Lib.antt"), "pub mod Other\npub mod Main\n").unwrap();
            std::fs::write(dir.join("Other.antt"), other).unwrap();
            "Main.antt"
        }
    };
    std::fs::write(dir.join(file), format!("{HEAD}{text}")).unwrap();
    // (one cache for the whole test program: the libraries are elaborated once)
    let cache = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("omega-cache-{}", std::process::id()));
    let out = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", cache)
        .arg(command)
        .arg(dir.join(file))
        .output()
        .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// The first error's `"matter"` in what `antt report` writes of a file with `HEAD` and `text`, with each term put in by its text.
fn matter(tag: &str, text: &str) -> serde_json::Value {
    use serde_json::Value;
    fn first_error(v: &Value) -> Option<&Value> {
        match v {
            Value::Object(o) if o.contains_key("matter") => Some(v),
            Value::Object(o) => o.values().find_map(first_error),
            Value::Array(a) => a.iter().find_map(first_error),
            _ => None,
        }
    }
    fn by_their_texts(v: &mut Value, terms: &Value) {
        if let Some(k) = v.get("term").and_then(Value::as_u64) {
            *v = terms[k as usize]["text"].clone();
        } else if let Some(o) = v.as_object_mut() {
            o.values_mut().for_each(|v| by_their_texts(v, terms));
        } else if let Some(a) = v.as_array_mut() {
            a.iter_mut().for_each(|v| by_their_texts(v, terms));
        }
    }
    let out = run("report", tag, None, text);
    let doc: Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let error = first_error(&doc).unwrap_or_else(|| panic!("no error with a matter: {doc}"));
    let mut matter = error["matter"].clone();
    by_their_texts(&mut matter, &error["terms"]);
    matter
}

/// The first error's whole `"message"` in what `antt report` writes of a file with `HEAD` and `text`. (The report cuts a long message, and says that it has: none of these is cut.)
fn said(tag: &str, text: &str) -> String {
    use serde_json::Value;
    fn first_error(v: &Value) -> Option<&Value> {
        match v {
            Value::Object(o) if o.contains_key("matter") => Some(v),
            Value::Object(o) => o.values().find_map(first_error),
            Value::Array(a) => a.iter().find_map(first_error),
            _ => None,
        }
    }
    let out = run("report", tag, None, text);
    let doc: Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let error = first_error(&doc).unwrap_or_else(|| panic!("no error with a matter: {doc}"));
    assert!(error.get("abridged").is_none(), "{tag}: the message is cut");
    error["message"].as_str().expect("a message").to_string()
}

/// What `omega` says, whole. The tests below hold parts of these sentences, and [`refusals_as_data`] the data; since the expressions that made the messages before are deleted, nothing else holds a sentence
/// whole. (Clauses that these texts do not draw are held by hand-made values: `antt-elab/src/matter/tests.rs`.)
#[test]
fn what_each_refusal_says() {
    let mut wrong = Vec::new();
    for (tag, text, wanted) in [
        (
            "w-model",
            "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = omega arith\n",
            "`omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `b` = 1, `a` = 0. It read 1 hypothesis about numbers. A fact that it needs may stand in no hypothesis: hand it over in the list, `omega h`; `grind` with the same list may prove it: it also splits on the premise of a hypothesis, opens more records and compares products by their factors",
        ),
        (
            "w-mark",
            "t : (a b : ℕ) (h : a ≤ b) → a ≤ b\nt a b h = omega (arith, ← h)\n",
            "`omega` takes a fact either way round, so its list has no use for the mark in `← h`: take it off",
        ),
    ] {
        let found = said(tag, text);
        if found != wanted {
            wrong.push(format!("SAID {tag} {found:?},"));
        }
    }
    assert!(
        wrong.is_empty(),
        "these say something else:\n{}",
        wrong.join("\n")
    );
}

/// A blank that an entry leaves open is looked for by `omega` and `grind`, and not by `grind_qf`.
#[test]
fn a_blank_in_an_entry_is_looked_for() {
    let law = "shut : ℕ → ℕ\nshut n = n\n\nlaw : (a b : ℕ) → shut a ≤ a + b\nunfolding shut\nlaw a b = omega arith\n\n";
    for (tactic, proves) in [("omega", true), ("grind", true), ("grind_qf", false)] {
        let by =
            format!("{law}u : (a : ℕ) → shut (a + 1) ≤ a + 3\nu a = {tactic} (arith, law _ 2)\n");
        let out = run("check", &format!("blank-{tactic}"), None, &by);
        assert_eq!(out.status.success(), proves, "{tactic}: {out:?}");
    }
}

/// A refusal names an entry whose blank at a record is decided in part, and says nothing of one whose blank is left open whole.
#[test]
fn a_refusal_names_an_entry_that_leaves_fields_open() {
    let law = "record Box : Type 0 where\n  low : ℕ\n  more : ℕ\n\nroom : Box → ℕ\nroom b = b.low + b.more\n\n\
        enough : (b : Box) → 1 ≤ b.low → 1 ≤ room b\nunfolding room\nenough b h = omega arith\n\n";
    for (tactic, entry, named) in [
        ("omega", "enough _ h", true),
        ("search", "enough _ h", true),
        ("omega", "enough _", false),
    ] {
        let by = format!(
            "{law}u : (b : Box) → 1 ≤ b.low → 2 ≤ room b\nu b h = {tactic} (arith, {entry})\n"
        );
        let out = check("fields-open", &by);
        let said = "write out the record or tuple left blank in `enough _ h`";
        assert!(out.contains("1 rejected"), "{out}");
        assert_eq!(out.contains(said), named, "{out}");
    }
}

/// A lemma's levels are found where its arguments are, of a bare name and of an entry that leaves them open.
#[test]
fn an_entrys_levels_are_found_for_each_instance() {
    let laws = "\
from std.Path use refl
from std.Bool use Bool, true

w {ℓ} : {A : Type ℓ} → A → ℕ
w x = 0

w_le {ℓ} : {A : Type ℓ} (x : A) → w x ≤ 3
unfolding w
w_le x = omega arith

w_le' {ℓ} : {A : Type ℓ} (n : ℕ) (x : A) → w x ≤ n
unfolding w
w_le' n x = omega arith

small {ℓ} : {A : Type ℓ} → A → Bool
small x = true

forth {ℓ} : {A : Type ℓ} (x : A) → small x ≡ true → w x ≤ 1
unfolding w
forth x h = omega arith

back {ℓ} : {A : Type ℓ} (x : A) → w x ≤ 1 → small x ≡ true
unfolding small
back x h = refl

record One {ℓ} : Type ℓ where

size {ℓ} : Type ℓ → ℕ
size A = 0

one {ℓ} : size (One {ℓ}) ≤ 1
unfolding size
one = omega arith

both {ℓ} : (size (One {ℓ}) ≤ 1) × (size (One {ℓ} → One {ℓ}) ≤ 2)
unfolding size
both = omega arith

sum {ℓ} : size (One {ℓ}) + size (One {ℓ} → One {ℓ}) ≤ 3
unfolding size
sum = omega arith

unseen {ℓ} : (n : ℕ) → size ℕ ≤ n
unfolding size
unseen n = omega arith

record Sized {ℓ} (A : Type ℓ) : Type ℓ where
  sz : A → ℕ
  bound : (x : A) → sz x ≤ 3

sz_le {ℓ} : {A : Type ℓ} ⦃s : Sized A⦄ (x : A) → s.sz x ≤ 3
sz_le ⦃s⦄ x = s.bound x

ruleset mine = (arith, w_le, forth, one)

";
    let proved = "\
bare : (n : ℕ) → w n ≤ 4
bare n = omega (arith, w_le)

two_levels : (n : ℕ) (A : Type 0) → w n + w A ≤ 6
two_levels n A = omega (arith, w_le)

a_parameter {κ} : {B : Type (κ + 1)} (b : B) → w b ≤ 4
a_parameter b = omega (arith, w_le)

applied : (n : ℕ) (A : Type 0) → w n + w A ≤ 6
applied n A = omega (arith, w_le' 3)

by_grind : (n : ℕ) (A : Type 0) → w n + w A ≤ 6
by_grind n A = grind (arith, w_le' 3)

by_search : (n : ℕ) (A : Type 0) → w n + w A ≤ 6
by_search n A = search (arith, w_le' 3)

forward : (A : Type 0) → small A ≡ true → w A ≤ 2
forward A h = omega (arith, forth)

backward {κ} : {B : Type κ} (b : B) → w b ≤ 0 → small b ≡ true
backward b h = omega (arith, back)

a_constant : size (One {0}) + size (One {2}) ≤ 2
a_constant = omega (arith, one)

a_pair {κ} : size (One {κ}) + size (One {κ} → One {κ}) ≤ 3
a_pair = omega (arith, both)

a_later_atom : size (One {1} → One {1}) ≤ 3
a_later_atom = omega (arith, sum)

in_brackets {κ} : {B : Type κ} ⦃s : Sized B⦄ (b : B) → s.sz b ≤ 4
in_brackets b = omega (arith, sz_le)

by_a_set : (n : ℕ) → small n ≡ true → w n + size (One {3}) ≤ 2
by_a_set n h = omega mine

tried : (n : ℕ) → w n ≤ 4
tried n = first_of (omega (arith, one), omega (arith, w_le))

idle : (n : ℕ) → n ≤ n + 1
idle n = omega (arith, unseen)

written : size ℕ ≤ 4
written = omega (arith, unseen {0} 4)

mod _ {κ} (B : Type κ) (b : B) where
  v {ℓ} : {A : Type ℓ} → A → ℕ
  v x = w b

  v_le {ℓ} : {A : Type ℓ} (x : A) → v x ≤ w b
  unfolding v
  v_le x = omega arith

  in_a_block : (n : ℕ) → v n + v b ≤ 6
  in_a_block n = omega (arith, v_le, w_le)
";
    let out = run("check", "levels", None, &format!("{laws}{proved}"));
    assert!(out.status.success(), "{out:?}");
    for (tag, text, words) in [
        (
            "levels-false",
            "t : size (One {1}) ≤ 0\nt = omega (arith, one)\n",
            "fails, at `size (One {1})` = 1",
        ),
        (
            "levels-idle",
            "t : size ℕ ≤ 4\nt = omega (arith, one)\n",
            "`one` was not used: nothing that fits it shows its levels",
        ),
        (
            "levels-at-0",
            "t : (n : ℕ) → w (One {1}) ≤ n\nt n = grind_qf (arith, w_le' n)\n",
            "`w_le' n` leaves a level open, and was taken at 0",
        ),
        (
            "levels-unseen",
            "t : size ℕ ≤ 4\nt = omega (arith, unseen)\n",
            "write the levels",
        ),
        (
            "levels-unseen-applied",
            "t : size ℕ ≤ 4\nt = omega (arith, unseen 3)\n",
            "the level argument {ℓ} of `unseen`",
        ),
    ] {
        let said = check(tag, &format!("{laws}{text}"));
        assert!(said.contains(words), "{tag}: {said}");
        assert!(!said.contains("lemma-ℓ"), "{tag}: {said}");
    }
}

/// What `omega` finds, as data: the whole matter of each row's refusal as `antt report` writes it. Each of the eleven codes has a row.
#[test]
fn refusals_as_data() {
    use serde_json::{Value, json};
    /// A `read` value: `told`, with every other field empty.
    fn reading(told: Value) -> Value {
        let mut all = json!({
            "part": null, "turned": null, "hypotheses_read": 0, "from_fields": null, "splits": 0, "apart": 0, "untried": 0, "unread": 0, "beyond": 0,
            "fields": null, "multiplying_stopped_at": null, "a_product_was_left_past": null, "splitting_stopped_at": null, "at_atoms": null,
        });
        for (key, value) in told.as_object().expect("an object") {
            all[key] = value.clone();
        }
        all
    }
    let of = |code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": { "spelled": "omega" }, "found": found });
    let at = |atom: &str, value: &str| json!({ "atom": atom, "value": value });
    let field = |name: &str| json!({ "form": "field", "name": { "spelled": name } });
    for (tag, text, wanted) in [
        // the counterexample: a signed number is written as text, since it may have up to 39 digits
        (
            "d-model",
            "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = omega arith\n",
            of(
                "omega-goal-does-not-follow",
                "nothing-found",
                json!({
                    "fails_at": [at("b", "1"), at("a", "0")], "atoms": 2, "at_zero": 1, "closed": null, "untied": null, "read": reading(json!({ "hypotheses_read": 1 })),
                }),
            ),
        ),
        (
            "d-counts",
            "from Prim.Native.Nat use ◌%◌\n\nt : (a b c : ℕ) → a ≢ b → c ≤ 3 → 8 ≤ a + a / 8\nt a b c n h = omega arith\n",
            of(
                "omega-goal-does-not-follow",
                "nothing-found",
                json!({
                    "fails_at": [at("a", "0"), at("a / 8", "0"), at("a % 8", "0"), at("b", "1")], "atoms": 4, "at_zero": 3, "closed": null, "untied": null,
                    "read": reading(json!({ "hypotheses_read": 2, "splits": 1, "apart": 1 })),
                }),
            ),
        ),
        // a part of the goal, with the way to it step by step
        (
            "d-part",
            "second : (a b : ℕ) → a ≤ b → (a ≤ b) × (b ≤ a) × (a ≤ a)\nsecond a b h = omega arith\n",
            of(
                "omega-goal-does-not-follow",
                "nothing-found",
                json!({
                    "fails_at": [at("b", "1"), at("a", "0")], "atoms": 2, "at_zero": 1, "closed": null, "untied": null,
                    "read": reading(json!({
                        "hypotheses_read": 1,
                        "part": { "way": [field("1")], "shown": "b ≤ a", "statement": 2, "statements": 3, "under_a_binder": false },
                    })),
                }),
            ),
        ),
        (
            "d-binder",
            "under-a-binder : (f : ℕ → ℕ) (n : ℕ) → f n ≤ n\nunder-a-binder f = omega arith\n",
            of(
                "omega-goal-does-not-follow",
                "nothing-found",
                json!({
                    "fails_at": [at("f n", "1"), at("n", "0")], "atoms": 2, "at_zero": 1, "closed": null, "untied": null,
                    "read": reading(json!({
                        "unread": 1,
                        "part": {
                            "way": [{ "form": "under", "binder": { "spelled": "n" } }], "shown": "f n ≤ n", "statement": 1, "statements": 1,
                            "under_a_binder": true,
                        },
                    })),
                }),
            ),
        ),
        // what a listed rule turned a part into. (The sentence then shows that, and not the part, which the report lists all the same, after the terms that the words show.)
        (
            "d-turned",
            "turned : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → m < n → P m n) (a b : ℕ) → (a ≤ a) × P a b\nturned P out a b = omega (arith, out)\n",
            of(
                "omega-goal-does-not-follow",
                "nothing-found",
                json!({
                    "fails_at": [at("a", "0"), at("b", "0")], "atoms": 2, "at_zero": 2, "closed": null, "untied": null,
                    "read": reading(json!({
                        "unread": 2, "turned": "a < b",
                        "part": { "way": [field("1")], "shown": "P a b", "statement": 2, "statements": 2, "under_a_binder": false },
                    })),
                }),
            ),
        ),
        // the list
        (
            "d-entry",
            "t : (a : ℕ) (u : Unit {0}) → a ≤ 0\nt a u = omega (arith, u)\n",
            of(
                "omega-entry-is-not-read",
                "entry-unusable",
                json!({
                    "entry": "u", "its_type": "Unit {0}", "fields": { "bound": null, "above_type_0": null, "sealed": [], "and_more_sealed": false },
                }),
            ),
        ),
        (
            "d-mark",
            "t : (a b : ℕ) (h : a ≤ b) → a ≤ b\nt a b h = omega (arith, ← h)\n",
            of(
                "omega-mark-on-an-entry",
                "entry-unusable",
                json!({ "entry": "← h" }),
            ),
        ),
    ] {
        assert_eq!(matter(tag, text), wanted, "{tag}");
    }
    // a goal, or a part of one, that it does not read
    for (tag, text, found) in [
        (
            "d-unread",
            "t : ℕ\nt = omega arith\n",
            r#"{"computes_to":null,"is":{"form":"of-a-kind","kind":{"form":"data-type","name":{"module":"Prim.Native.Nat","spelled":"ℕ","whole":"Prim.Native.Nat.ℕ"}}},"shown":"ℕ","stand_ins":[],"way":[],"whole_is":null}"#,
        ),
        (
            "d-unread-part",
            "t : (P : ℕ → Type 0) (n : ℕ) → (n ≤ n) × P n\nt P n = omega arith\n",
            r#"{"computes_to":null,"is":{"form":"stuck-on-a-variable","splitting_helps":false,"variable":{"spelled":"P"}},"shown":"P n","stand_ins":[],"way":[{"form":"field","name":{"spelled":"1"}}],"whole_is":{"form":"product","of":2}}"#,
        ),
        (
            "d-unread-sealed",
            "Shut : Type 0\nShut = ℕ\n\nt : Shut\nt = omega arith\n",
            r#"{"computes_to":null,"is":{"definition":{"module":"scratch","spelled":"Shut","whole":"scratch.Shut"},"form":"stuck-on-what-does-not-unfold","in_a_signature":false},"shown":"Shut","stand_ins":[],"way":[],"whole_is":null}"#,
        ),
        (
            "d-unread-stand-in",
            "t : (G : (a : ℕ) → a ≤ a → Type 0) (a : ℕ) → (x : a ≤ a) × G a x\nt G a = omega arith\n",
            r#"{"computes_to":null,"is":{"form":"stuck-on-a-variable","splitting_helps":false,"variable":{"spelled":"G"}},"shown":"G a proof0","stand_ins":[{"variable":{"spelled":"proof0"},"way":[{"form":"field","name":{"spelled":"0"}}]}],"way":[{"form":"field","name":{"spelled":"1"}}],"whole_is":{"form":"product","of":2}}"#,
        ),
    ] {
        let found = serde_json::from_str(found).expect("it is JSON");
        let wanted = of("omega-goal-is-not-read", "call-ill-formed", found);
        assert_eq!(matter(tag, text), wanted, "{tag}");
    }
    // the elaborator's own refusal, held with its matter
    let open = matter(
        "d-open",
        "from std.Path use subst\n\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nt : (Q : ℕ → Type 0) (n : ℕ) → Q (dbl (n + 1)) → Q (dbl (suc n))\nt Q n q = subst (λ (k : ℕ). Q (dbl k)) (omega arith) q\n",
    );
    let held = &open["found"]["refusal"];
    assert_eq!(
        [&open["code"], &held["kind"], &held["matter"]["code"]],
        [
            "omega-goal-is-not-determined",
            "CannotInfer",
            "term-for-the-kernel-mentions-something-open"
        ]
    );
    // a definition that does not unfold where the call stands, by its whole name and its module, which no word prints
    let sealed = matter(
        "d-seal",
        "Sealed : ℕ → Type 0\nSealed n = (n ≤ 3) × (1 ≤ n)\n\nt : (n : ℕ) → Sealed n → n ≤ 3\nt n h = omega arith\n",
    );
    assert_eq!(sealed["found"]["read"]["from_fields"], 0, "{sealed}");
    assert_eq!(
        sealed["found"]["read"]["fields"],
        json!({
            "bound": null,
            "above_type_0": null,
            "sealed": [{ "spelled": "Sealed", "whole": "scratch.Sealed", "module": "scratch" }],
            "and_more_sealed": false,
        }),
    );
    // The walk's limit on records, with its two figures and the first record that it did not enter. Of 130 pairs side by side the last hypothesis is walked first: so `h1` is the first of the two
    // that are not entered.
    let pairs: String = (0..130)
        .map(|k| format!("(h{k} : (w {k} ≡ w {}) × (w {k} ≤ 9)) ", k + 1))
        .collect();
    let hs: String = (0..130).map(|k| format!(" h{k}")).collect();
    let cut = matter(
        "d-cut",
        &format!("axiom w : ℕ → ℕ\naxiom u : ℕ\n\nt : {pairs}→ w 0 ≡ u\nt{hs} = cc\n"),
    );
    assert_eq!(
        cut["found"]["what"]["fields"]["bound"],
        json!({ "form": "records", "most": 128, "deep": 64, "first_not_entered": "h1" }),
        "{cut}"
    );
    // the solver's steps
    let hard = hard_for_the_solver();
    let stopped = matter(
        "d-solving",
        &format!("t : (x : ℕ → ℕ) → {hard} → ⊥\nt x h = omega arith\n"),
    );
    assert_eq!(
        (
            &stopped["code"],
            &stopped["class"],
            &stopped["found"]["most"]
        ),
        (
            &json!("omega-solving-stopped"),
            &json!("bound-met"),
            &json!(200_000)
        ),
        "{stopped}"
    );
    // What a rule made of the goal is held as the sentence prints it: so the report finds it among the message's terms. (The rule's match
    // forces `dbl (suc a)`.)
    let turned = matter(
        "d-turned-plain",
        &format!(
            "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nt : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → m < n → P (suc m) n) (a : ℕ) (x : ℕ → ℕ) → (a + x 0 ≤ 1) × {hard} → P (dbl (suc a)) (x 0)\nt P out a x h = omega (arith, out)\n"
        ),
    );
    assert_eq!(
        (&turned["code"], &turned["found"]["read"]["turned"]),
        (&json!("omega-solving-stopped"), &json!("suc (dbl a) < x 0")),
        "{turned}"
    );
}

/// A tuple of facts about `x : ℕ → ℕ` that the solver does not decide within its steps: 45 numbers, each 0 or 1, and seven weighted sums that are each to be half their weights.
fn hard_for_the_solver() -> String {
    let mut seed = 7u64;
    let mut facts: Vec<String> = (0..45).map(|x| format!("(x {x} ≤ 1)")).collect();
    for _ in 0..7 {
        let mut weight = || {
            seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
            (seed >> 33) % 100
        };
        let weights: Vec<u64> = (0..45).map(|_| weight()).collect();
        let sum: Vec<String> = (weights.iter().enumerate())
            .map(|(x, w)| format!("{w} * x {x}"))
            .collect();
        let half = weights.iter().sum::<u64>() / 2;
        facts.push(format!("({} ≡ {half})", sum.join(" + ")));
    }
    facts.join(" × ")
}

#[test]
fn each_refusal_says_why() {
    for (tag, text, said) in [
        (
            "model",
            "t : (a b : ℕ) → a ≤ b → b ≤ a\nt a b h = omega arith\n",
            &[
                "the goal does not follow from what it read",
                "`b` = 1, `a` = 0",
                "It read 1 hypothesis about numbers.",
            ][..],
        ),
        (
            "atoms",
            "t : (f : ℕ → ℕ) (a b : ℕ) → f (a + b) ≡ f (b + a)\nt f a b = omega arith\n",
            &[
                "`f (a + b)` = 1, `f (b + a)` = 0",
                "It read 0 hypotheses about numbers.",
            ],
        ),
        (
            "goal",
            "t : (a : ℕ) → ℕ\nt a = omega arith\n",
            &[
                "`omega` proves `a ≤ b`, `a < b`, `a ≡ b` and `a ≢ b` between native numbers",
                "`omega` does not read the goal: it is the data type `ℕ`. The goal is `ℕ`.",
            ],
        ),
        (
            "entry",
            "t : (a : ℕ) (u : Unit {0}) → a ≤ 0\nt a u = omega (arith, u)\n",
            &["`omega` does not read the entry `u`"],
        ),
        (
            "whole-numbers",
            "t : (x y z : ℕ) → 7 * x + 5 * y ≡ 4 * z + 8 → ⊥\nt x y z h = omega arith\n",
            &["the goal fails, at `x` = 1, `y` = 1, `z` = 1."],
        ),
        (
            "mark",
            "t : (a b : ℕ) (h : a ≤ b) → a ≤ b\nt a b h = omega (arith, ← h)\n",
            &["has no use for the mark in `← h`"],
        ),
        (
            "counts",
            "t : (a b c : ℕ) → a ≢ b → c ≤ 3 → 8 ≤ a + a / 8\nt a b c n h = omega arith\n",
            &[
                "It read 2 hypotheses about numbers",
                ", and split 1 time(s), of which this is one case.",
            ],
        ),
    ] {
        let out = check(tag, text);
        assert!(out.contains("TacticRefused"), "{tag}:\n{out}");
        for s in said {
            assert!(out.contains(s), "{tag}: no {s:?} in:\n{out}");
        }
    }
}

/// A hypothesis that the text cannot name where the call stands is not read, and one that it can is read without being listed.
#[test]
fn the_hypotheses_in_reach_are_read() {
    let out = check(
        "reach",
        "t : (a b : ℕ) → a < b → a ≤ b\nt a b h = omega arith\n\nu : (a b : ℕ) → a < b → a ≤ b\nu a b _ = omega arith\n",
    );
    assert!(
        out.contains("1 declaration(s) admitted, 1 rejected"),
        "{out}"
    );
    assert!(out.contains("(in `u`)") || out.contains("in `u`"), "{out}");
}

/// A lemma is taken at the eliminator that a fired clause leaves, and at an atom that shows its argument under a binder; not at another function's eliminator.
#[test]
fn a_lemma_is_read_late_at_an_atom() {
    let out = check(
        "late",
        "abbrev sub : ℕ → ℕ → ℕ\nsub zero n = zero\nsub (suc m) zero = suc m\nsub (suc m) (suc n) = sub m n\n\n\
         abbrev bus : ℕ → ℕ → ℕ\nbus zero n = n\nbus (suc m) zero = m\nbus (suc m) (suc n) = bus m n\n\n\
         mod _ (l : (n : ℕ) → sub n zero ≡ n) (M : (ℕ → ℕ) → ℕ) (L : (c : ℕ) → M (λ x. x + c) ≤ c) (a : ℕ) where\n\
         \x20 fired : sub (suc a) 1 < a + 1\n  fired = omega (arith, l)\n\n\
         \x20 under : M (λ x. x + a) < a + 1\n  under = omega (arith, L)\n\n\
         \x20 another : bus (suc a) 1 < a + 1\n  another = omega (arith, l)\n",
    );
    assert!(
        out.contains("4 declaration(s) admitted, 1 rejected") && out.contains("`another`"),
        "{out}"
    );
}

/// A rule is applied at the call that a fired clause leaves; a hole is a term like another; of a statement only the type counts.
#[test]
fn a_rule_is_read_late_and_holes_are_terms() {
    let text = "axiom P : ℕ → Type 0\naxiom g : ℕ → ℕ\n\nabbrev w : ℕ → ℕ\nw zero = 7\nw (suc k) = w k\n
axiom q : (k : ℕ) → P (w k) → g k ≤ 1\n\nlate : (m : ℕ) → P (w (suc m)) → g m ≤ 2\nlate m h = omega q\n
holes : (a b : ℕ) → a ≤ b\nholes a b = let n : ℕ = ? + 1 in let h : a ≤ n = ? in let k : n ≤ b = ? in omega\n
solved : (a : ℕ) → 0 < a → 0 < a + 1\nsolved a = λ _. let v : 0 < a + 1 = _ in let z : 0 < a + 2 = omega only in omega\n";
    let out = check("late-rule", text);
    assert!(!out.contains("TacticRefused"), "{out}");
    let text =
        "over : ℕ\nover = let x : ℕ = ? in let a : suc x ≤ 3 = ? in let r : x ≤ 3 = omega in 0\n";
    let out = check("over-a-hole", text);
    assert!(!out.contains("`omega`:"), "{out}");
    let text = "axiom l : (a : ℕ) → 1 ≤ a → 0 < 1\n\nbare : 0 < 1\nbare = l ? omega\n";
    let out = check("at-a-hole", text);
    assert!(out.contains("the goal is not yet determined"), "{out}");
    // (an entry whose check waits for a hole is refused)
    let text =
        "abbrev G : ℕ → Type 0\nG zero = ℕ\nG (suc n) = ℕ\n\naxiom l : (n k : ℕ) → 0 ≤ n + k\n
t : (n k : ℕ) → 0 ≤ n + k\nt n k = let x : ℕ = ? in let c : G x = ? in omega (l n c)\n";
    let out = check("waits-for-a-hole", text);
    assert!(
        out.contains("this entry's type is not yet determined"),
        "{out}"
    );
}

/// A hypothesis about a tuple fits any term of its type by η, and at first not again the term that this brings; another one does.
#[test]
fn a_second_fit_by_eta_comes_last() {
    let text = "mod _ (μ : ℕ × ℕ × ℕ → ℕ) (next : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (step : (p s a : ℕ) → μ (p, s, a) ≤ μ (next p s a)) (p s a c : ℕ) where\n\
         \x20 plain : μ (next p s a) < c → μ (p, s, a) < c\n  plain h = omega arith\n\n\
         \x20 by_eta : (r : ℕ × ℕ × ℕ) → μ (next r.0 r.1 r.2) < c → μ r < c\n  by_eta r h = omega arith\n\n\
         two : (μ ν : ℕ × ℕ → ℕ) (nx : ℕ → ℕ → ℕ × ℕ) (r : ℕ × ℕ) → ((a b : ℕ) → μ (a, b) ≤ ν (nx a b)) → ((a b : ℕ) → ν (a, b) ≤ 5) → μ r ≤ 5\ntwo μ ν nx r h g = omega arith\n\n\
         twice : (μ : ℕ × ℕ → ℕ) (nx : ℕ → ℕ → ℕ × ℕ) (r : ℕ × ℕ) → ((a b : ℕ) → μ (a, b) ≡ μ (nx a b) + 1) → 2 ≤ μ r\ntwice μ nx r h = omega arith\n";
    let out = check("eta-once", text);
    assert!(out.contains("4 declaration(s) admitted"), "{out}");
}

/// `search` makes no second attempt once `grind` has refused its goal, unless `grind` asks for one.
#[test]
fn search_does_not_try_again_after_grind() {
    let text = "abbrev sub : ℕ → ℕ → ℕ\nsub zero n = zero\nsub (suc m) zero = suc m\nsub (suc m) (suc n) = sub m n\n\n\
         mod _ (l : (n : ℕ) → sub n zero ≡ n) (w : ℕ → ℕ) (a : ℕ) where\n\
         \x20 fired : w (sub (suc a) 1) ≡ a\n  fired = search (arith, l)\n\n\
         \x20 plain : w (sub a 0) ≡ a\n  plain = search (arith, l)\n";
    let law = "record Mon : Type 0 where\n  op : ℕ → ℕ → ℕ\n  e : ℕ\n  law : (x : ℕ) → op x e ≡ x\n\naxiom f : ℕ → ℕ → ℕ\naxiom f-zero : (x : ℕ) → f x 0 ≡ x\n\n\
         instance abbrev m : Mon\nm = record { op = f; e = 0; law = f-zero }\n\nunit : ⦃n : Mon⦄ (x : ℕ) → n.op x n.e ≡ x\nunit ⦃n⦄ x = n.law x\n\n\
         t : (w : ℕ → ℕ) (a b : ℕ) → b ≡ f a 0 → w b ≡ w a\nt w a b h = search (arith, unit)\n";
    let out = check("asks", law);
    assert!(out.contains(" 0 rejected"), "{out}");
    let out = run("report", "once", None, text);
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let all = report["declarations"].as_array().expect("declarations");
    let steps = |n: usize| all[all.len() - n]["steps"]["elaboration"].as_u64().unwrap();
    assert!(2 * steps(2) < 3 * steps(1), "{} {}", steps(2), steps(1));
}

/// A term of another type at a fact about numbers is told of `omega`, which proves these, and of no laws but those of `^`, `/` and `%`. Inside another type, `simp` with the named laws works, and so does `omega` with `rw`.
#[test]
fn a_mismatch_at_a_fact_about_numbers_names_omega() {
    let goals = |by: &str| {
        let rows = [
            "0 < j → j - 1 + 1 ≡ j",
            "j < 9 → j < 10",
            "j + 1 ≤ j → ⊥",
            "j ≡ 2 → j < j + 1",
            "j * suc k ≤ 9 → j * k + j ≤ 9",
        ];
        let row = |(n, ty)| format!("t{n} : (j k : ℕ) → {ty}\nt{n} j k h = {by}\n\n");
        rows.iter().enumerate().map(row).collect::<String>()
    };
    let out = check("named", &goals("h"));
    let told = "`omega` may prove what is wanted; `omega h` also reads a term `h`";
    assert_eq!(out.matches(told).count(), 5, "{out}");
    assert!(!out.contains("unary_clauses"), "{out}");
    let out = check("named-by", &goals("omega arith"));
    assert!(out.contains("5 declaration(s) admitted"), "{out}");
    let out = check(
        "power",
        "t : (j k : ℕ) → j ^ k * j ≤ 9 → j ^ suc k ≤ 9\nt j k h = h\n",
    );
    assert!(out.contains(told) && out.contains("unary_clauses"), "{out}");
    let boxed = "data Box : Type 0 where\n  box : ℕ → Box\n\nt : (j : ℕ) → box j ≡ box j → box (j + 0) ≡ box j\nt j h = h\n";
    let out = check("boxed", boxed);
    assert!(
        !out.contains(told) && out.contains("unary_clauses"),
        "{out}"
    );
    let indexed = |of: &str| {
        format!("data V {of} : Type 0 where\n\nt : (n : ℕ) → V n → V (0 + n)\nt n v = v\n")
            .replace(": ℕ : Type", ": ℕ → Type")
    };
    for (of, in_an_index) in [(": ℕ", true), ("(n : ℕ)", false)] {
        let out = check("indexed", &indexed(of));
        assert_eq!(out.contains("index it by"), in_an_index, "{out}");
    }
    let mapped = "t : (g : ℕ → Unit {0}) (j k : ℕ) → j + 1 ≡ k → g (j + 1) ≡ g k × Unit {0}\nt g j k h = h\n\nu : (P : ℕ → Type 0) (g : ℕ → P 0) (j k : ℕ) → j + 1 ≡ k → g (j + 1) ≡ g k\nu P g j k h = h\n";
    let out = check("mapped", mapped);
    assert!(!out.contains(told), "{out}");
    let out = check(
        "divisor",
        "t : (j k : ℕ) → j ≡ j → j / k * k ≡ j\nt j k h = h\n",
    );
    assert!(out.contains(told) && out.contains("literals"), "{out}");
    let inside = |by: &str| {
        format!(
            "from native.Numerals use unary_clauses\nfrom native.Nat use zero-add\n\nt : (P : ℕ → Type 0) (n : ℕ) → P n → P (0 + n)\nt P n h = {by}\n"
        )
    };
    let out = check("inside", &inside("h"));
    assert!(!out.contains(told) && out.contains("`zero-add`"), "{out}");
    for by in [
        "simp (unary_clauses, zero-add) h",
        "let e : 0 + n ≡ n = omega arith in rw e h",
    ] {
        let out = check("inside-by", &inside(by));
        assert!(out.contains("1 declaration(s) admitted"), "{by}: {out}");
    }
}

/// The laws of an operation are not advised where the two types only mention it, or where a line cures the refusal. They stay where it keeps the two apart, also beside a shut definition.
#[test]
fn an_operation_that_is_only_mentioned_is_not_advised_on() {
    for (text, dropped) in [
        (
            "t : (P : ℕ → ℕ → Type 0) (a b r : ℕ) → P a (r + 1) → P b (r + 1)\nt P a b r h = h\n",
            Some("nothing-stands-between"),
        ),
        (
            "size : ℕ\nsize = 64\n\nat : ℕ → ℕ\nat n = n * size\n\nt : (P : ℕ → Type 0) → P (2 * 64) → P (at 2)\nunfolding at\nt P h = h\n",
            Some("a-trial-passed"),
        ),
        (
            "t : (P : ℕ → Type 0) (f : (n : ℕ) → P (suc n) → ℕ) (n : ℕ) (p : P (n + 1)) → f n p ≡ 0\nt P f n p = ?\n",
            None,
        ),
        (
            "k : ℕ\nk = 3\n\nt : (P : ℕ → ℕ → Type 0) (f : (n : ℕ) → P k (suc n) → ℕ) (n : ℕ) (p : P k (n + 1)) → f n p ≡ 0\nt P f n p = ?\n",
            None,
        ),
        (
            "same : (A : Type 0) → A → A\nsame A a = a\n\nt : (P : ℕ → ℕ → Type 0) (a b r : ℕ) → P a (r + 1) → P b (r + 1)\nt P a b r h = same _ h\n",
            Some("nothing-stands-between"),
        ),
    ] {
        let out = check("mentioned", text);
        assert!(out.contains("TypeMismatch"), "{out}");
        assert_eq!(out.contains("unary_clauses"), dropped.is_none(), "{out}");
        assert!(!out.contains("; (in"), "{out}");
        let matter = matter("mentioned-data", text);
        let mut added = matter["added"].as_array().into_iter().flatten();
        let why = added.find_map(|entry| entry["why"]["form"].as_str());
        assert_eq!(why, dropped, "{matter}");
    }
}

/// A hypothesis that the goal does not need stops nothing: not one with a long numeral, and splits that have nothing to do with the goal are not made.
#[test]
fn what_the_goal_does_not_need_stops_nothing() {
    let out = check(
        "needless",
        "t : (a b : ℕ) → b ≤ 10 ^ 160 → a ≤ a + 1\nt a b h = omega arith\n\n\
         u : (a c d e f g h i j : ℕ) → (c - d) + (d - e) + (e - f) + (f - g) + (g - h) + (h - i) + (i - j) ≤ c → a ≤ a + 1\nu a c d e f g h i j p = omega arith\n",
    );
    assert!(
        out.contains("2 declaration(s) admitted, 0 rejected"),
        "{out}"
    );
}

/// An entry that is not read is passed over by a proof that does without it, with a note if the list writes it.
#[test]
fn an_entry_that_is_not_read_stops_no_proof_that_does_without_it() {
    let text = "t : (a : ℕ) (u : Unit {0}) (f : ℕ → ℕ) → a ≤ a + 1\nt a u f = omega (arith, u, f)\n\n\
        axiom size : ℕ → ℕ\naxiom pos : (a : ℕ) → 1 ≤ size a\nruleset sizes = (pos, size)\n\n\
        by_the_set : (a : ℕ) → 0 < size a\nby_the_set a = omega (arith, sizes)\n";
    let out = check("passed-over", text);
    let notes = out.matches("`omega` does not read this entry, and went on without it");
    assert!(out.contains(" 0 rejected") && notes.count() == 2, "{out}");
}

/// The reason leads, and a name that is not read follows, whether the list writes it or a set brings it. A row still passes over the call.
#[test]
fn an_entry_that_is_not_read_does_not_hide_the_reason() {
    let text = "pair : (a : ℕ) → (a ≡ a) × (ℕ → ℕ)\npair a = (λ _. a, λ x. x)\n\nruleset both = (pair)\n\n\
        set : (a : ℕ) → a ≡ a + 1\nset a = omega both\n\nlist : (a : ℕ) → a ≡ a + 1\nlist a = omega pair\n\n\
        row : (P : ℕ → Type 0) → P 0 → P 0\nrow P p = first_of (omega both, assumption)\n\n\
        term : (Big : ℕ → Type 0) (a : ℕ) → Big a → 9 ≤ a\nterm Big a b = omega (both, b)\n";
    let out = check("reason-first", text);
    for name in ["set", "list"] {
        let lead = format!("in `{name}`: `omega`: the goal does not follow from what it read");
        assert!(out.contains(&lead), "{out}");
    }
    // (a term that is not read leads)
    assert!(
        out.contains("in `term`: `omega` does not read the entry `b`"),
        "{out}"
    );
    let besides = out.matches("Besides, `omega` does not read the entry `pair`");
    assert!(
        besides.count() == 2
            && out.contains("`first_of` passed over this call")
            && out.contains("(`both` is a set: it stands here for `pair`.)"),
        "{out}"
    );
}

/// A refusal points at an equation with a flag that no listed rule takes: of `omega` and of `search`, in reach and in a field.
#[test]
fn a_refusal_points_at_an_equation_with_a_flag() {
    let head = "data B : Type 0 where\n  on : B\n  off : B\n\naxiom below : ℕ → ℕ → B\naxiom says : (a b : ℕ) → below a b ≡ on → a < b\n\nabbrev slow : ℕ → B\nslow zero = on\nslow (suc n) = slow n\n\n";
    for (fact, call, notes) in [
        ("below a b ≡ on", "omega arith", 1),
        ("(a ≤ a) × (off ≡ below a b)", "search arith", 1),
        ("below b a ≡ on", "omega (arith, says)", 0),
        ("below b a ≡ on", "search (arith, says)", 0),
        ("on ≡ on", "omega arith", 0),
        ("slow 100000000 ≡ on", "omega arith", 1),
    ] {
        let out = check(
            "flag",
            &format!("{head}t : (a b : ℕ) → {fact} → a < b\nt a b h = {call}\n"),
        );
        let said = out
            .matches("`omega` does not read the equation, and")
            .count();
        assert!(out.contains("the goal fails, at") && said == notes, "{out}");
    }
    // (also if the later steps are cut)
    let text = format!(
        "{head}abbrev add : ℕ → ℕ → ℕ\nadd a zero = a\nadd a (suc b) = suc (add a b)\n
axiom law : (a b : ℕ) → add a b ≡ b + a\n\nt : (z : B) (x : ℕ → ℕ) → z ≡ on → {} → add (add (x 0) (x 1)) 0 ≡ 3\nt z x e h = omega law\n",
        hard_for_the_solver()
    );
    let out = check("cut", &text);
    assert!(out.contains("if `z ≡ on` is needed"), "{out}");
}

/// Numbers of any length, as they are written and on the way.
#[test]
fn long_numbers_are_read_and_multiplied() {
    let text = "t : (a : ℕ) → a ≤ 10 ^ 39 → a < 10 ^ 39 + 1\nt a h = omega arith\n\n\
                u : (x y : ℕ) → y < 2 ^ 64 → y * 14029467366897019727 / 2 ^ 64 * 11400714819323198485 / 2 ^ 64 < 2 ^ 64\nu x y p = omega arith\n\n\
                v : (a : ℕ) → a ≤ a + 10 ^ 1600\nv a = omega arith\n\n\
                w : (x y : ℕ) → (10 ^ 90 + 1) * x ≤ 3 * y + 1 → (10 ^ 80 + 7) * y ≤ 5 * x + 1 → x ≤ 0\nw x y p q = omega arith\n";
    let out = check("long-numbers", text);
    assert!(out.contains("4 declaration(s) admitted"), "{out}");
}

/// What holds at fractions and at no whole numbers is refuted; and many bounds on two atoms are no obstacle.
#[test]
fn it_decides_for_whole_numbers() {
    let bounds: String = (1..=63)
        .map(|i| {
            let (a, b) = (i + 1, i + 2);
            format!(
                "{a} * x ≤ {b} * y + 1000 → {b} * y ≤ {a} * x + {} → ",
                1000 + i
            )
        })
        .collect();
    let names: String = (1..=126).map(|j| format!(" h{j}")).collect();
    let text = format!(
        "t : (x y : ℕ) → 27 ≤ 11 * x + 13 * y → 11 * x + 13 * y ≤ 45 → 9 * y ≤ 7 * x + 10 → 7 * x ≤ 9 * y + 4 → ⊥\nt x y p q r s = omega arith\n\n\
         u : (x y z : ℕ) → 7 * x + 5 * y ≡ 4 * z + 8 → x + y + z ≤ 2 → x ≡ y\nu x y z p q = omega arith\n\n\
         v : (x y : ℕ) → {bounds}x ≤ 4000\nv x y{names} = omega arith\n"
    );
    let out = check("whole-numbers", &text);
    assert!(out.contains("3 declaration(s) admitted"), "{out}");
}

/// A chain of links that each hold by whole numbers alone; a case split may decide what is too hard without it; and a very long numeral that the proof does not need costs little.
#[test]
fn chains_hard_cases_and_idle_long_numerals() {
    let each = |n: usize, of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<String>();
    let hard = hard_for_the_solver();
    let text = format!(
        "from std.Logic use ◌⊎◌\n\n\
         chain : ({}x20 : ℕ) → {}x0 ≤ x20\nchain {}x20 {}= omega arith\n\n\
         split : (x : ℕ → ℕ) → {hard} → (x 0 ≡ 5) ⊎ (x 1 ≡ 5) → ⊥\nsplit x h s = omega arith\n\n\
         idle : (x y : ℕ) → x ≤ 10 ^ 100000 → x ≤ y → y ≤ 3 → x ≤ 3\nidle x y p q r = omega arith\n",
        each(20, &|i| format!("x{i} y{i} w{i} ")),
        each(20, &|i| format!(
            "5 * x{i} + y{i} ≤ 5 * x{} + 4 → y{i} ≡ 5 * w{i} → ",
            i + 1
        )),
        each(20, &|i| format!("x{i} y{i} w{i} ")),
        each(20, &|i| format!("p{i} q{i} ")),
    );
    let out = check("chains", &text);
    assert!(out.contains("3 declaration(s) admitted"), "{out}");
}

/// Past its counts of atoms, facts, splits and cases `omega` goes by steps. What the kernel checks does not grow with what the proof leaves aside.
#[test]
fn past_its_counts_it_goes_by_steps() {
    let each = |n: usize, of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<String>();
    let (xs, hs) = (
        each(200, &|i| format!("x{i} ")),
        each(200, &|i| format!("h{i} ")),
    );
    let differences = each(30, &|i| format!("(x{i} - x{}) + ", i + 1));
    let text = format!(
        "chain : ({xs}x200 : ℕ) → {}x0 ≤ x200\nchain {xs}x200 {hs}= omega arith\n\n\
         far : (f : ℕ → ℕ) (a b {xs}: ℕ) → a + 3 ≤ f b → {}a < f b + x0\nfar f a b {xs}h {hs}= omega arith\n\n\
         sum : ({xs}: ℕ) → {}0 ≡ {}0\nsum {xs}= omega arith\n\n\
         splits : ({xs}: ℕ) → x0 ≤ {differences}x1\nsplits {xs}= omega arith\n\n\
         untrue : ({xs}: ℕ) → {differences}0 ≤ x0\nuntrue {xs}= omega arith\n",
        each(200, &|i| format!("x{i} ≤ x{} → ", i + 1)),
        each(200, &|i| format!("f x{i} ≤ a + x{i} → ")),
        each(200, &|i| format!("x{i} + ")),
        each(200, &|i| format!("x{} + ", 199 - i)),
    );
    let out = run("report", "past-the-counts", None, &text);
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let all = report["declarations"].as_array().expect("declarations");
    let of = |name: &str| (all.iter().find(|d| d["name"] == name)).expect("a row");
    for name in ["chain", "far", "sum", "splits"] {
        assert_eq!(of(name)["status"], "admitted", "{}", of(name));
    }
    let kernel = of("far")["steps"]["kernel"].as_u64().expect("steps");
    assert!(kernel < 40_000, "{kernel} steps");
    let said = of("untrue")["errors"][0]["message"].to_string();
    assert!(said.contains("the goal fails, at"), "{said}");
    // (where the steps end too, the refusal names the bound, and says that it went on)
    let hard = hard_for_the_solver();
    let out = check(
        "gave-up",
        &format!("t : (x : ℕ → ℕ) → {hard} → ⊥\nt x h = omega arith\n"),
    );
    let said = "`omega` then went on past its bounds, and gave up: for that it has 1000000 steps in a call";
    assert!(out.contains(said), "{out}");
}

#[test]
fn a_division_by_zero_is_known() {
    let text = "from Prim.Native.Nat use ◌%◌\n\nt : (d : ℕ) → (d / 0 ≡ 0) × (d % 0 ≡ d) × (5 / 0 ≡ 0)\nt d = omega arith\n";
    let out = check("by-zero", text);
    assert!(out.contains("1 declaration(s) admitted"), "{out}");
}

/// Quotients and remainders come as equations, many in one goal.
#[test]
fn many_quotients_and_remainders() {
    let sum = "(a * 2 ^ 7 % 2 ^ 64 + a / 2) + b * 2 ^ 4 % 2 ^ 64 + (c * 2 ^ 9 % 2 ^ 64 + c)";
    let bytes: Vec<String> = (0..8)
        .map(|k| format!("p / 2 ^ {} % 2 ^ 8 * 2 ^ {}", 8 * k, 8 * k))
        .collect();
    let text = format!(
        "from Prim.Native.Nat use ◌%◌\n\n\
         t : (a b c : ℕ) → a ≤ 255 → b ≤ 255 → c ≤ 255 → {sum} + ({sum}) / 2 ^ 10 < 2 ^ 64\nt a b c h i j = omega arith\n\n\
         u : (p : ℕ) → p < 2 ^ 64 → {} ≡ p\nu p h = omega arith\n\n\
         w : (x v : ℕ) → x < 2 ^ 32 → v ≡ x % 256 * 16777216 + x / 256 % 256 * 65536 + x / 65536 % 256 * 256 + x / 16777216 → x / 65536 ≡ x / 256 / 256 → x / 16777216 ≡ x / 256 / 256 / 256 → x / 16777216 < 256\nw x v h i j k = omega arith\n",
        bytes.join(" + ")
    );
    let out = check("equations", &text);
    assert!(out.contains("3 declaration(s) admitted"), "{out}");
}

/// A long atom is shown as far as 300 bytes, so that what follows it is still read.
#[test]
fn a_long_atom_is_cut_in_a_counterexample() {
    let long = vec!["a"; 200].join(" ");
    let arrows = vec!["ℕ"; 201].join(" → ");
    let text =
        format!("t : (f : {arrows}) (a b : ℕ) → b ≤ f {long} → b ≤ 0\nt f a b p = omega arith\n");
    let out = check("atom-that-is-cut", &text);
    let cut = format!("`f{}…`", &" a".repeat(200)[..299]);
    assert!(out.contains(&cut), "{out}");
}

/// A value that is too long to tell is left out of the counterexample, and counted.
#[test]
fn a_long_value_is_left_out_of_a_counterexample() {
    let text = "t : (a b : ℕ) → 10 ^ 40 ≤ a → 3 ≤ b → a ≤ b\nt a b p q = omega arith\n";
    let out = check("long-value", text);
    let said = "the goal fails, at `b` = 3, and others: 1 in all, 0 of them at 0.";
    assert!(out.contains(said), "{out}");
    let text = "t : (x z : ℕ) → 10 ^ 40 ≤ z → x + z ≤ 0\nt x z p = omega arith\n\nu : (z : ℕ) → 10 ^ 40 ≤ z → z ≤ 0\nu z p = omega arith\n";
    let out = check("long-values", text);
    let said = [
        "at `x` = 0, and others: 1 in all, 0 of them at 0.",
        "fails, at values of which some are too long to tell.",
    ];
    assert!(said.iter().all(|said| out.contains(said)), "{out}");
    // hypotheses that leave the width together stop no proof that does without them
    let text = "t : (x y : ℕ) → (10 ^ 90 + 1) * x ≤ 3 * y + 1 → (10 ^ 80 + 7) * y ≤ 5 * x + 1 → x ≤ 2 → 2 * x ≤ 4\nt x y p q r = omega arith\n";
    let out = check("long-and-idle", text);
    assert!(out.contains("1 declaration(s) admitted"), "{out}");
}

/// What the walk over a record's fields could not look into is told: a definition that does not unfold where the call stands.
#[test]
fn a_seal_that_stops_the_walk_is_named() {
    let text = "Sealed : ℕ → Type 0\nSealed n = (n ≤ 3) × (1 ≤ n)\n\n\
                t : (n : ℕ) → Sealed n → n ≤ 3\nt n h = omega arith\n\n\
                u : (n : ℕ) → Sealed n → n ≤ 3\nunfolding Sealed\nu n h = omega arith\n";
    let out = check("seal", text);
    assert!(
        out.contains("2 declaration(s) admitted, 1 rejected"),
        "{out}"
    );
    assert!(
        out.contains(
            "It could not look into what is stated by `Sealed`, which does not unfold here."
        ),
        "{out}"
    );
}

/// A refusal says how many of the hypotheses have nothing to do with the goal, and its values are of the goal's part alone.
#[test]
fn what_is_apart_from_the_goal_is_counted_and_not_shown() {
    let out = check(
        "apart",
        "t : (a b c d : ℕ) → c ≤ d → a ≤ b → b ≤ a\nt a b c d p q = omega arith\n",
    );
    assert!(out.contains("`b` = 1, `a` = 0."), "{out}");
    assert!(
        out.contains(
            "It read 2 hypotheses about numbers. 1 of them has no atom in common with the goal, directly or through others, and is not absurd by itself."
        ),
        "{out}"
    );
}

/// Eight numbers up to 6 are not all different. The values that are shown break only hypotheses that were left out, which do not count as read.
#[test]
fn what_was_left_out_does_not_count_as_read() {
    let pairs = (0..8).flat_map(|i| (0..i).map(move |j| format!("x{i} ≢ x{j} → ")));
    let stated: String = (0..8)
        .map(|i| format!("x{i} ≤ 6 → "))
        .chain(pairs)
        .collect();
    let named = |x: &str, n| (0..n).map(|i| format!("{x}{i} ")).collect::<String>();
    let (xs, hs) = (named("x", 8), named("h", 36));
    let text = format!("t : ({xs}: ℕ) → {stated}⊥\nt {xs}{hs}= omega arith\n");
    let said = check("left-out", &text);
    assert!(said.contains("It read 32 hypotheses"), "{said}");
    let told = "It left out 4 in which it met a bound of its own. The values may break those";
    assert!(said.contains(told), "{said}");
}

/// A hypothesis that passes the counts by itself leaves its group empty. And an atom under one part's binder is none under another's.
#[test]
fn an_empty_group_and_binders_side_by_side() {
    let names = Vec::from_iter((0..70).map(|i| format!("x{i}")));
    let (all, sum) = (names.join(" "), names.join(" + "));
    let text = format!(
        "t : (a b {all} : ℕ) → {sum} ≤ 3 → a < b → a ≤ b\nt a b {all} h k = omega arith\n\n\
         u : (a b {all} : ℕ) → {sum} ≤ 3 → a ≤ b\nu a b {all} h = search arith\n\n\
         v : (f : ℕ → ℕ) → ((p : 0 ≤ 1) (x : ℕ) → f x ≤ 3 → f x ≤ 4) × ((q : 0 ≤ 2) (y : ℕ) → f y ≤ 5 → f y ≤ 6)\nv f = omega arith\n\n\
         w : (f : ℕ → ℕ) (l : (n : ℕ) → f n ≤ n) (a : ℕ) → (f a ≤ a + 1) × ((x : ℕ) → x ≤ x + 1) × (f a ≤ a + 2)\nw f l a = omega (arith, l)\n"
    );
    let said = check("empty-group", &text);
    assert!(
        said.contains("3 declaration(s) admitted, 1 rejected") && !said.contains("panicked"),
        "{said}"
    );
}

/// A field that the call's author could not write is not read, nor is what stands behind one.
#[test]
fn a_private_field_is_not_read() {
    let other = "from Prim.Native.Nat use ℕ, ◌≤◌\n\n\
                 pub record R : Type 0 where\n  pub m : ℕ\n  hid : m ≤ 3\n  pub shown : m ≤ 5\n\n\
                 pub record Q : Type 0 where\n  inner : R\n  pub k : ℕ\n";
    let text = "from scratch.Other use R, Q\n\n\
                t : (c : R) → c.m ≤ 5\nt c = omega arith\n\n\
                u : (c : R) → c.m ≤ 3\nu c = omega arith\n\n\
                v : (q : Q) (n : ℕ) → q.k ≤ n → n ≤ q.k\nv q n h = omega arith\n";
    let out = check_beside("private", Some(other), text);
    assert!(
        out.contains("1 declaration(s) admitted, 2 rejected"),
        "{out}"
    );
    assert!(!out.contains(".hid") && !out.contains(".inner"), "{out}");
    // (of `v`: its own hypothesis, and nothing from behind `inner`)
    assert!(out.contains("in `v`: `omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `n` = 1, `q.k` = 0. It read 1 hypothesis about numbers."), "{out}");
}

/// Nor does `cc` conclude anything of such a field from two equal records.
#[test]
fn cc_concludes_nothing_of_a_private_field() {
    let other = "from Prim.Native.Nat use ℕ\n\npub record R : Type 0 where\n  pub shown : ℕ\n  hid : ℕ\n\n\
                 abbrev pub mk : ℕ → ℕ → R\nmk a b = record { shown = a; hid = b }\n";
    let text = "from scratch.Other use mk\n\n\
                t : (a b c d : ℕ) → mk a b ≡ mk c d → a ≡ c\nt a b c d e = cc\n\n\
                u : (a b c d : ℕ) → mk a b ≡ mk c d → b ≡ d\nu a b c d e = cc\n";
    let out = check_beside("private-cc", Some(other), text);
    assert!(
        out.contains("1 declaration(s) admitted, 1 rejected") && out.contains("in `u`"),
        "{out}"
    );
}

/// `cc` joins the successor of what equals a numeral to the next numeral.
#[test]
fn cc_reads_a_numeral_as_a_successor() {
    let text = "t : (a : ℕ) → a ≡ 3 → suc a ≡ 4\nt a e = cc\n\n\
                u : (a b : ℕ) → a ≡ suc b → 2 ≡ b → 4 ≡ suc a\nu a b e e' = cc\n\n\
                v : (a : ℕ) → a ≡ 3 → suc a ≡ 5\nv a e = cc\n";
    let out = check("numeral-cc", text);
    assert!(
        out.contains("2 declaration(s) admitted, 1 rejected") && out.contains("in `v`"),
        "{out}"
    );
}

/// Where `cc` gives up on two large numerals, it names them and what to call, which passes.
#[test]
fn cc_names_two_numerals_that_it_could_not_tell_apart() {
    let text = "t : (a : ℕ) → a ≡ 20000 → a ≡ 40004 → ⊥\nt a p q = cc\n\n\
                u : (a : ℕ) → a ≡ 20000 → a ≡ 40004 → ⊥\nu a p q = grind arith\n";
    let out = check("two-numerals-cc", text);
    let said = "The equations make the different literals `20000` and `40004` equal, and `cc` takes numerals apart one `suc` at a time; `grind` tells them apart at once";
    assert!(
        out.contains("1 declaration(s) admitted, 1 rejected") && out.contains(said),
        "{out}"
    );
}

/// Parts with no case split are all asked, however many: an absurd pair behind forty parts of one fact each proves the goal.
#[test]
fn an_absurd_part_is_found_behind_many() {
    let n = 40;
    let vars: String = (1..=n).map(|i| format!(" c{i} d{i}")).collect();
    let facts: String = (1..=n).map(|i| format!("c{i} ≤ d{i} → ")).collect();
    let names: String = (1..=n).map(|i| format!(" h{i}")).collect();
    let text = format!(
        "t : (a b x y{vars} : ℕ) → a < b → b < a → {facts}x + 1 ≡ y\nt a b x y{vars} p q{names} = omega arith\n"
    );
    let out = check("many", &text);
    assert!(
        out.contains("1 declaration(s) admitted, 0 rejected"),
        "{out}"
    );
}

/// A chain of `n` records, each with the one before it, a number, and a fact that ties the two numbers. With `units`, each has a `Unit` and a pair of them besides.
fn chain(n: usize, units: bool) -> String {
    let more = match units {
        true => "  pub nothing : Unit {0}\n  pub nothings : Unit {0} × Unit {0}\n",
        false => "",
    };
    let mut text = "record At0 : Type 0 where\n  pub x0 : ℕ\n\n".to_string();
    for i in 1..=n {
        text += &format!(
            "record At{i} : Type 0 where\n  pub before : At{}\n{more}  pub x{i} : ℕ\n  pub step{i} : before.x{} ≤ x{i}\n\n",
            i - 1,
            i - 1
        );
    }
    text + &format!(
        "far : (c : At{n}) → (c{}).x0 ≤ c.x{n}\nfar c = omega arith\n",
        ".before".repeat(n)
    )
}

/// Where the goal does not follow, the refusal names `grind`, which proves what wants cases on a premise or the order of two products.
#[test]
fn grind_proves_what_the_refusal_names_it_for() {
    for (tag, goal) in [
        ("by-cases", "(a < b → c ≡ 1) → (b ≤ a → c ≡ 1) → c ≡ 1"),
        ("by-factors", "a < b → c ≤ c → a * c + c ≤ b * c"),
    ] {
        let text =
            |tactic: &str| format!("t : (a b c : ℕ) → {goal}\nt a b c h k = {tactic} arith\n");
        let out = check(tag, &text("omega"));
        assert!(
            out.contains("`grind` with the same list may prove it"),
            "{out}"
        );
        let out = check(tag, &text("grind"));
        assert!(out.contains("0 rejected"), "{out}");
    }
}

/// Where the walk over the fields stops at its bound, `cc`'s refusal says so, and names the first record that it did not enter. `omega` goes on past the bound.
#[test]
fn the_walks_bound_is_told() {
    let out = check("deep", &chain(150, false));
    assert!(out.contains(" 0 rejected"), "{out}");
    // (The count: 130 pairs side by side, the last bound first. Two are not entered, `h1` and then `h0`.)
    let pairs: String = (0..130)
        .map(|k| format!("(h{k} : (w {k} ≡ w {}) × (w {k} ≤ 9)) ", k + 1))
        .collect();
    let names: String = (0..130).map(|k| format!(" h{k}")).collect();
    let out = check(
        "count",
        &format!(
            "axiom w : ℕ → ℕ\naxiom u : ℕ\n\nby-omega : {pairs}→ w 0 ≡ u\nby-omega{names} = omega arith\n\nby-cc : {pairs}→ w 0 ≡ u\nby-cc{names} = cc\n"
        ),
    );
    let said = "it enters at most 128 records that have a field, at most 64 deep, and counts those with labels and no name apart. The first that it did not enter is `h1`.";
    assert_eq!(out.matches(said).count(), 1, "{out}");
    assert!(
        out.contains(&format!("{said} `cc` uses each equation as it stands")),
        "{out}"
    );
}

/// A record type with labels and no name has a count of its own: 96 of them leave the 128 to the declared records behind them.
#[test]
fn records_with_no_name_are_counted_apart() {
    let all = |each: &dyn Fn(usize) -> String| (5..=100).map(each).collect::<String>();
    let out = check(
        "no-name",
        &format!(
            "record Fact (a b : ℕ) : Type 0 where\n  holds : a ≤ b\n\n\
             record Other (a b : ℕ) : Type 0 where\n  n : ℕ\n\n\
             record All (a b : ℕ) : Type 0 where\n{}  last : record {{ it : record {{ fact : Fact a b }} }}\n\n\
             t : (a b : ℕ) → All a b → a ≤ b\nt a b h = omega arith\n",
            all(&|k| format!("  f{k} : record {{ other : Other a b }}\n")),
        ),
    );
    assert!(
        out.contains("4 declaration(s) admitted, 0 rejected"),
        "{out}"
    );
}

/// A record with no field is not counted: it holds nothing, and nothing lies behind it. (Here each link has three such, and one pair of them, which is counted: 2 · 60 records and `At0`, 121. With the three counted, the 128 would end at the twenty-sixth link.)
#[test]
fn a_record_with_no_field_is_not_counted() {
    let out = check("units", &chain(60, true));
    assert!(out.contains("0 rejected"), "{out}");
}

/// A field that is a record with a type in it is not entered, and the refusal names it. A hypothesis or a listed term is entered whatever its universe.
#[test]
fn a_field_above_type_0_is_not_entered() {
    let out = check(
        "large",
        "record Model : Type 1 where
  pub Carrier : Type 0
  pub n : ℕ
  pub small : n ≤ 3
  pub other : ℕ
  pub same : n ≡ other
  pub P : ℕ → Type 0
  pub lift : (a : ℕ) → a ≤ 3 → P a

record Given : Type 1 where
  pub model : Model
  pub m : ℕ
  pub fits : m ≤ 3

record Boxed {ℓ} (A : Type ℓ) : Type ℓ where
  pub it : A
  pub k : ℕ
  pub tiny : k ≤ 3

own-field : (g : Given) → g.m ≤ 4
own-field g = omega arith

a-hypothesis : (w : Model) → w.n ≤ 4
a-hypothesis w = omega arith

listed : (g : Given) → g.model.n ≤ 4
listed g = omega (arith, g.model)

listed-for-search : (g : Given) → g.model.n ≤ 3
listed-for-search g = search g.model

at-any-level : (p : Boxed (Type 0) × ℕ) → p.0.k ≤ 4
at-any-level p = omega arith

listed-for-cc : (g : Given) (f : ℕ → ℕ) → f g.model.n ≡ f g.model.other
listed-for-cc g f = cc g.model.same

by-grind : (g : Given) → g.model.n ≤ 4
by-grind g = search arith

by-omega : (g : Given) → g.model.n ≤ 4
by-omega g = omega arith

by-search : (g : Given) → g.model.n ≤ 3
by-search g = search

by-cc : (g : Given) (f : ℕ → ℕ) → f g.model.n ≡ f g.model.other
by-cc g f = cc

axiom the-given : Given

inside-an-entry : the-given.model.n ≤ 4
inside-an-entry = omega (arith, the-given)

it-is-listed : (g : Given) → g.model.n ≤ 2
it-is-listed g = omega (arith, g.model)

it-is-listed-for-search : (g : Given) → g.model.n ≤ 2
it-is-listed-for-search g = search g.model

a-function : (g : Given) (a : ℕ) → a ≤ 2 → g.model.P a
a-function g a p = omega arith

a-listed-function : (g : Given) (a : ℕ) → a ≤ 2 → g.model.P a
a-listed-function g a p = omega (arith, g.model.lift)
",
    );
    assert!(
        out.contains("11 declaration(s) admitted, 7 rejected"),
        "{out}"
    );
    let said = "It does not enter a record with a type in it, nor all records above `Type 0` if they are many; here not `g.model`: list the fact that is needed from there";
    assert_eq!(out.matches(said).count(), 3, "{out}");
    assert!(out.contains("here not `the-given.model`"), "{out}");
    assert_eq!(out.matches("It does not enter").count(), 4, "{out}");
    assert!(
        out.contains("if a function in `g.model` proves it, list that function"),
        "{out}"
    );
}

/// Such a record is entered if it holds no type.
#[test]
fn a_record_of_facts_is_entered_in_any_universe() {
    let out = check(
        "facts",
        "record Facts : Type 1 where
  pub n : ℕ
  pub small : n ≤ 3
  pub other : ℕ
  pub same : n ≡ other
  pub large : (p : ℕ → Type 0) → p n → p other

facts-for-omega : (c : Facts × ℕ) → c.0.n ≤ 4
facts-for-omega c = omega arith

facts-for-search : (c : Facts × ℕ) → c.0.n ≤ 3
facts-for-search c = search

facts-for-cc : (c : Facts × ℕ) (f : ℕ → ℕ) → f c.0.n ≡ f c.0.other
facts-for-cc c f = cc

record Cut (A : Type 0) : Type 1 where
  pub n : ℕ
  pub small : n ≤ 3
  pub lower : A → (P : Type 0) × IsProp P

a-family-in-a-pair : (c : Cut ℕ × ℕ) → c.0.n ≤ 4
a-family-in-a-pair c = omega arith

record Cuts : Type 1 where
  pub n : ℕ
  pub small : n ≤ 3
  pub at : ℕ → Cut ℕ

a-function-into-one : (c : Cuts × ℕ) → c.0.n ≤ 4
a-function-into-one c = omega arith

record Held : Type 1 where
  pub n : ℕ
  pub small : n ≤ 3
  pub cut : Cut ℕ
  pub facts : ℕ → Facts

one-as-a-value : (c : Held × ℕ) → c.0.n ≤ 4
one-as-a-value c = omega arith

",
    );
    assert!(
        out.contains("8 declaration(s) admitted, 2 rejected"),
        "{out}"
    );
    assert!(
        out.contains("in `a-family-in-a-pair`") && out.contains("in `a-function-into-one`"),
        "{out}"
    );
}

#[test]
fn a_count_that_is_met_among_such_records_is_told() {
    let many: String = (0..130).map(|i| format!("  b{i} : Big\n")).collect();
    let out = check(
        "many-large",
        &format!(
            "record Large (A : Type 0) : Type 1 where\n  it : A\n\nrecord Big : Type 1 where\n  n : ℕ\n  p : Large (n ≤ 5)\n\n\
             record All : Type 1 where\n{many}\nt : (a : All) → a.b129.n ≤ 5\nt a = search\n"
        ),
    );
    assert!(out.contains("did not enter is `a.b"), "{out}");
}

#[test]
fn a_record_that_only_wraps_is_not_counted() {
    let many: String = (0..130)
        .map(|i| format!("  w{i} : Wrap (n ≤ {i})\n"))
        .collect();
    let out = check(
        "wrapped",
        &format!(
            "record Wrap (A : Type 0) : Type 0 where\n  it : A\n\nrecord Last (n : ℕ) : Type 0 where\n  a : 7 < n\n  b : 7 < n\n\n\
             record All (n : ℕ) : Type 0 where\n{many}  last : Last n\n\nt : (n : ℕ) → All n → 7 < n\nt n a = search\n"
        ),
    );
    assert!(out.contains("4 declaration(s) admitted"), "{out}");
    // (it is counted in a walk that no depth bounds)
    let out = check(
        "wrapped-deep",
        "record Big (A : Type 0) : Type 1 where\n  it : A\n\nrecord Up (A : Type 1) : Type 1 where\n  it : A\n\n\
         abbrev B : ℕ → Type 1\nB zero = Big ℕ\nB (suc n) = Up (B n)\n\n\
         record Out (a : ℕ) : Type 1 where\n  fact : Big (a ≤ 3)\n  n : ℕ\n\n\
         u : (a : ℕ) → Out a → Up (B 3000) → a ≤ 3\nu a c d = assumption\n",
    );
    assert!(out.contains("5 declaration(s) admitted"), "{out}");
}

/// A fact in a record above `Type 0` is reached before 130 records that lie deeper; and by `omega`, which goes on past the counts, behind 130 of its kind.
#[test]
fn a_record_of_facts_is_entered_in_its_turn() {
    let calls: String = (0..130).map(|i| format!("  c{i} : Call {i}\n")).collect();
    let many: String = (0..130).map(|i| format!("  p{i} : ℕ × ℕ\n")).collect();
    let out = check(
        "in-turn",
        &format!(
            "axiom f : ℕ → ℕ\n\nrecord Large (A : Type 0) : Type 1 where\n  it : A\n\nrecord Call (k : ℕ) : Type 1 where\n  n : ℕ\n  p : Large (f k ≤ 5)\n\n\
             record Wide : Type 0 where\n{many}\nrecord All (k : ℕ) : Type 1 where\n  wide : Wide\n  call : Call k\n\n\
             t : (k : ℕ) → All k → f k ≤ 5\nt k a = search\n\n\
             record Calls (k : ℕ) : Type 1 where\n{calls}  last : Call k\n\nu : (k : ℕ) → Calls k → f k ≤ 6\nu k a = omega\n"
        ),
    );
    assert!(out.contains("7 declaration(s) admitted"), "{out}");
}

/// What the walk would spend on such a field goes to the others: the fact lies three records deep in `c`, and `g.wide` holds 130 records.
#[test]
fn a_field_above_type_0_takes_nothing_from_the_count() {
    let wide: String = (0..130).map(|i| format!("  pub p{i} : ℕ × ℕ\n")).collect();
    let out = check(
        "wide-field",
        &format!(
            "record Wide : Type 1 where\n  pub A : Type 0\n{wide}\nrecord Given : Type 1 where\n  pub wide : Wide\n\nt : (g : Given) (n : ℕ) (c : ℕ × (ℕ × (ℕ × (ℕ × (n ≤ 3))))) → n ≤ 4\nt g n c = omega arith\n"
        ),
    );
    assert!(out.contains("0 rejected"), "{out}");
}

/// A listed record behind a seal: the refusal names the seal.
#[test]
fn a_listed_record_behind_a_seal() {
    let out = check(
        "listed",
        "Sealed : ℕ → Type 0\nSealed n = (n ≤ 3) × (1 ≤ n)\n\nt : (n : ℕ) → Sealed n → n ≤ 3\nt n h = omega (arith, h)\n",
    );
    assert!(out.contains("does not read the entry `h`"), "{out}");
    assert!(
        out.contains(
            "It could not look into what is stated by `Sealed`, which does not unfold here."
        ),
        "{out}"
    );
}

/// For `search` only so many parts with case splits are read anew, and the refusal says of how many it did not find out.
#[test]
fn the_parts_that_were_not_tried_are_counted() {
    let n = 17;
    let vars: String = (0..n).map(|i| format!(" c{i} d{i}")).collect();
    let facts: String = (0..n).map(|i| format!("c{i} - d{i} ≤ 9 → ")).collect();
    let names: String = (0..n).map(|i| format!(" h{i}")).collect();
    let text = format!("t : (x y{vars} : ℕ) → {facts}x ≤ y\nt x y{vars}{names} = search arith\n");
    let out = check("untried", &text);
    assert!(out.contains("17 of them have no atom in common with the goal, directly or through others; for 1 group(s) of those it did not find out whether they are absurd by themselves."), "{out}");
}

/// Of many atoms a refusal shows those that are not 0.
#[test]
fn of_many_atoms_those_that_are_not_zero_are_shown() {
    let text = "t : (a b c d e f g h i : ℕ) → 1 ≤ a → 1 ≤ b → a + b + c + d + e + f + g + h + i ≤ 0\nt a b c d e f g h i p q = omega arith\n";
    let out = check("shown", text);
    assert!(
        out.contains("the goal fails, at `a` = 1, `b` = 1, and 0 for every other atom."),
        "{out}"
    );
}

/// A part apart from the goal that is absurd at whole numbers alone.
#[test]
fn a_part_that_is_absurd_at_whole_numbers_is_found() {
    let text = "t : (p q x y z : ℕ) → 4 * x + 5 * y + 6 * z ≡ 2 → 4 * y + 4 * z ≡ 5 * x + 1 → (y + 1000 ≤ x → ⊥) → p ≤ q\nt p q x y z h1 h2 h0 = omega arith\n";
    let out = check("order", text);
    assert!(
        out.contains("1 declaration(s) admitted, 0 rejected"),
        "{out}"
    );
}

/// An entry that is an implication is a rule: forward from a hypothesis or a field that `omega` does not read,
/// backward from a goal that it does not read.
#[test]
fn a_listed_implication_is_a_rule() {
    let text = "\
forward : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (a b c : ℕ) → P a b → P b c → a + 2 ≤ c\n\
forward P into a b c h k = omega (arith, into)\n\n\
backward : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → m < n → P m n) (a b : ℕ) → a + 1 ≤ b → P a (b + 1)\n\
backward P out a b h = omega (arith, out)\n\n\
both : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (out : (m n : ℕ) → m < n → P m n) (a b c : ℕ) → P a b → P b c → P a c\n\
both P into out a b c h k = omega (arith, into, out)\n\n\
a_field : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (a b : ℕ) → ℕ × P a b → a ≤ b\n\
a_field P into a b h = omega (arith, into)\n\n\
a_listed_fact : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (f : (n : ℕ) → P n (n + n)) (a : ℕ) → a ≤ a + a\n\
a_listed_fact P into f a = omega (arith, f a, into)\n\n\
a-declared-name : (a b : ℕ) → IsLe (compare a b) → a ≤ b + 1\n\
a-declared-name a b h = omega (arith, le_by_compare)\n\n\
without : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (a b : ℕ) → P a b → a ≤ b\n\
without P into a b h = omega arith\n\n\
no-rule : (P : ℕ → ℕ → Type 0) (f : (m n : ℕ) → P m n → P n m) (a : ℕ) → a ≤ 0\n\
no-rule P f a = omega (arith, f)\n";
    let out = check(
        "rules",
        &format!(
            "from Prim.Native.Nat use compare\nfrom native.Bridge use IsLe, le_by_compare\n\n{text}"
        ),
    );
    assert!(
        out.contains("6 declaration(s) admitted, 2 rejected"),
        "{out}"
    );
    assert!(
        out.contains("in `without`: `omega`: the goal does not follow from what it read."),
        "{out}"
    );
    assert!(
        out.contains("in `no-rule`: `omega` does not read the entry `f`"),
        "{out}"
    );
    assert!(
        out.contains(
            "and a rule: a function whose last argument or whose result is such a statement or a pair of such, and not both,"
        ),
        "{out}"
    );
}

/// What a rule is, at its edges: a conclusion that is a negation; a premise that is one; an implicit argument; a
/// constructor that peels a numeral; a clause with patterns; a goal that is known only through a solved unknown; a record that a rule fits, of
/// which a field is needed too, in reach and listed.
#[test]
fn rules_at_their_edges() {
    let text = "\
neg-le : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m ≤ n → ⊥) (a b : ℕ) → P a b → b < a\n\
neg-le P into a b h = omega (arith, into)\n\n\
neg-ne : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m ≢ n) (a b : ℕ) → P a b → a ≤ b → a < b\n\
neg-ne P into a b h k = omega (arith, into)\n\n\
neg-premise : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → (m ≤ n → ⊥) → P m n) (a b : ℕ) → b < a → P a b\n\
neg-premise P out a b h = omega (arith, out)\n\n\
peel : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P (suc m) n → m < n) (b : ℕ) → P 1 b → 0 < b\n\
peel P into b h = omega (arith, into)\n\n\
matched : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → P m n → m < n) (a b : ℕ) → P a b → a ≤ b\n\
matched P into zero b h = omega (arith, into)\n\
matched P into (suc a) b h = omega (arith, into)\n\n\
need : (P : ℕ → ℕ → Type 0) {x : ℕ} → x ≡ 2 → P x 3 → ℕ\n\
need P e p = 0\n\n\
solved : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → m < n → P m n) (b : ℕ) (e : b ≡ 2) (h : b < 3) → ℕ\n\
solved P out b e h = need P e (omega (arith, out))\n\n\
by-compare : {m n : ℕ} → IsLe (compare m n) → m ≤ n\n\
by-compare {m} {n} t = le_by_compare m n t\n\n\
implicit : (a b : ℕ) → IsLe (compare a b) → a ≤ b + 1\n\
implicit a b h = omega (arith, by-compare)\n\n\
record B (m : ℕ) : Type 0 where\n  lo : 3 ≤ m\n\n\
fits-and-root : (rule : (m : ℕ) → B m → m ≤ 3) (a : ℕ) → B a → a ≡ 3\n\
fits-and-root rule a h = omega (arith, rule)\n\n\
listed-record : (rule : (m : ℕ) → B m → m ≤ 3) (f : (m : ℕ) → B m) (a : ℕ) → a ≡ 3\n\
listed-record rule f a = omega (arith, rule, f a)\n";
    let out = check(
        "edges",
        &format!(
            "from Prim.Native.Nat use compare\nfrom native.Bridge use IsLe, le_by_compare\n\n{text}"
        ),
    );
    assert!(
        out.contains("12 declaration(s) admitted, 0 rejected"),
        "{out}"
    );
}

/// Every rule that fits a hypothesis or a field is applied to it: one lemma at two functions is two rules.
#[test]
fn every_rule_that_fits_is_applied() {
    let text = "\
axiom Made : ℕ → ℕ → Type 0\naxiom reads : (f : ℕ → ℕ) (x y : ℕ) → Made x y → f x ≡ f y\naxiom apart : (x y : ℕ) → Made x y → x ≢ y\n\n\
first : (lo up : ℕ → ℕ) (a b : ℕ) → Made a b → lo b ≤ 3 → lo a ≤ 3\nfirst lo up a b m h = omega (arith, reads lo, reads up)\n\n\
second : (lo up : ℕ → ℕ) (a b : ℕ) → Made a b → up b ≤ 3 → up a ≤ 3\nsecond lo up a b m h = omega (arith, reads lo, reads up)\n\n\
in-a-field : (up : ℕ → ℕ) (a b : ℕ) → ℕ × Made a b → a ≤ b → (a < b) × (up a ≡ up b)\nin-a-field up a b m h = omega (arith, apart, reads up)\n";
    let out = check("every-rule", text);
    assert!(out.contains(" admitted, 0 rejected"), "{out}");
}

/// An argument in `⦃ ⦄` that the match leaves is looked up, wherever it stands; at an atom it may also be a hypothesis.
#[test]
fn an_instance_argument_is_looked_up() {
    let pre = "\
record Sized (A : Type 0) : Type 0 where\n  size : A → ℕ\n\naxiom Nice : Type 0 → Type 0\naxiom Test : {A : Type 0} → A → A → Type 0\naxiom len : {A : Type 0} → A → ℕ\n\
instance axiom nice : Nice ℕ\naxiom first : {A : Type 0} ⦃n : Nice A⦄ (x : A) → len x ≤ 10\naxiom last : {A : Type 0} (x : A) ⦃n : Nice A⦄ → len x ≤ 10\n\
axiom shown : {A : Type 0} ⦃s : Sized A⦄ (x : A) → s.size x ≤ 10\naxiom alone : ⦃n : Nice ℕ⦄ → len zero ≤ 10\n\
axiom from : {A : Type 0} ⦃n : Nice A⦄ (x y : A) → Test x y → len x ≤ len y\naxiom to : {A : Type 0} ⦃n : Nice A⦄ (x y : A) → len x ≤ len y → Test x y\n\
axiom by : {A : Type 0} → Nice A → A → ℕ\naxiom later : {A : Type 0} ⦃n : Nice A⦄ (x : A) → len x + by n x ≤ 10\n\
axiom tested : {A : Type 0} (x : A) ⦃n : Nice A⦄ → Test x x → len x ≤ 10\n\
axiom W : Type 0\naxiom weigh : W → ℕ\ninstance abbrev sized : Sized W\nsized = record { size = weigh }\n\n";
    let under = "(A : Type 0) (a : A)";
    let all = [
        ("(a : ℕ) → len a ≤ 11".to_string(), "a", "first"),
        ("(a : ℕ) → len a ≤ 11".into(), "a", "last"),
        ("len zero ≤ 11".into(), "", "alone"),
        (
            "(a : ℕ) → Test a zero → len a ≤ len zero + 1".into(),
            "a h",
            "from",
        ),
        (
            "(a : ℕ) → len a < len zero → Test a zero".into(),
            "a h",
            "to",
        ),
        (
            format!("{under} (s : Sized A) → s.size a ≤ 11"),
            "A a s",
            "shown",
        ),
        // (it has unfolded)
        ("(w : W) → weigh w ≤ 11".into(), "w", "shown"),
        (format!("{under} → Nice A → len a ≤ 11"), "A a n", "first"),
        (
            format!("{under} → Nice A → len a ≤ 11"),
            "A a n",
            "first ⦃n = n⦄",
        ),
        (
            format!("{under} (n : Nice A) → by n a ≤ 11"),
            "A a n",
            "later",
        ),
        (
            format!("{under} → Nice A → Test a a → len a ≤ 11"),
            "A a n h",
            "tested",
        ),
    ];
    let each = |(n, (goal, bound, by)): (usize, &(String, &str, &str))| {
        format!("t{n} : {goal}\nt{n} {bound} = omega (arith, {by})\n\n")
    };
    let text: String = all.iter().enumerate().map(each).collect();
    let out = check("instances", &format!("{pre}{text}"));
    assert!(out.contains(" admitted, 0 rejected"), "{out}");
    let none = format!("{pre}t : {under} → len a ≤ 11\nt A a = omega (arith, first)\n");
    let out = check("no-instance", &none);
    assert!(out.contains("write it in the list"), "{out}");
}

/// What cannot fire is no rule, and is refused as an entry that is not read: a lemma no term of which shows all its arguments, one with two premises that ends in a bare
/// variable's bound, one whose premise is a function type and no denial. A variable
/// that stands twice in a premise fits only what has one thing in both places. A goal that a rule has turned is shown as it was turned.
#[test]
fn what_is_no_rule_is_refused() {
    let text = "\
bare-lemma : (f : ℕ → ℕ) (bound : (m n : ℕ) → f m ≤ f n + 3) (a : ℕ) → f a ≤ f 0 + 4\n\
bare-lemma f bound a = omega (arith, bound)\n\n\
two-premises : (P Q : ℕ → Type 0) (r : (m : ℕ) → P m → Q m → m ≤ 3) (a : ℕ) → P a → Q a → a ≤ 4\n\
two-premises P Q r a p q = omega (arith, r)\n\n\
twice : (P : ℕ → ℕ → Type 0) (into : (n : ℕ) → P n n → n ≤ 3) (a b : ℕ) → P a b → a ≤ 3\n\
twice P into a b h = omega (arith, into)\n\n\
one-way : (P : ℕ → ℕ → Type 0) (out : (m n : ℕ) → m < n → P m n) (a b : ℕ) → P a b → P a b\n\
one-way P out a b h = omega (arith, out)\n\n\
neg-unread : (P : ℕ → ℕ → Type 0) (into : (m n : ℕ) → (P m n → P n m) → n ≤ m) (a b : ℕ) → (P a b → P b a) → b ≤ a\n\
neg-unread P into a b h = omega (arith, into)\n";
    let out = check("no-rule", text);
    assert!(
        out.contains("0 declaration(s) admitted, 5 rejected"),
        "{out}"
    );
    assert!(
        out.contains("in `bare-lemma`: `omega` does not read the entry `bound`"),
        "{out}"
    );
    assert!(
        out.contains("in `two-premises`: `omega` does not read the entry `r`"),
        "{out}"
    );
    assert!(
        out.contains("in `neg-unread`: `omega` does not read the entry `into`"),
        "{out}"
    );
    assert!(
        out.contains("Any other lemma is listed with its arguments, `lemma x`."),
        "{out}"
    );
    assert!(
        out.contains("in `twice`: `omega`: the goal does not follow from what it read."),
        "{out}"
    );
    assert!(out.contains("in `one-way`: `omega`: a listed rule or a hypothesis proves the goal from `a < b`, and that does not follow from what it read. All of that holds, and it fails, at"), "{out}");
}

/// Where the statement would have to come from the proof, the refusal says that it is `omega` that waits for it.
#[test]
fn a_goal_that_is_not_determined() {
    let text = "from std.Path use subst\n\n\
                abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
                t : (Q : ℕ → Type 0) (n : ℕ) → Q (dbl (n + 1)) → Q (dbl (suc n))\n\
                t Q n q = subst (λ (k : ℕ). Q (dbl k)) (omega arith) q\n";
    let out = check("undetermined", text);
    assert!(out.contains("`omega` proves a statement that is known where the call stands; here the statement would have to come from its proof."), "{out}");
}

/// Where to see which fields are records takes much computing, the walk breaks off, and the refusal says so.
#[test]
fn the_walk_breaks_off_after_its_steps() {
    let fields: String = (0..16)
        .map(|i| {
            format!(
                "  d{i} : After {}many{} 1\n",
                "(s ".repeat(i),
                ")".repeat(i)
            )
        })
        .collect();
    let text = format!(
        "data U : Type 0 where\n  z : U\n  s : U → U\n\n\
         abbrev dbl : U → U\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\n\
         abbrev many : U\nmany = {}s z{}\n\n\
         abbrev After : U → ℕ → Type 0\nAfter z m = zero ≤ m\nAfter (s n) m = After n m\n\n\
         record Inner : Type 0 where\n  p : ℕ\n  q : ℕ\n  le : p ≤ q\n\n\
         record Outer : Type 0 where\n{fields}  inner : Inner\n\n\
         t : (c : Outer) → c.inner.p ≤ c.inner.q\nt c = omega arith\n",
        "dbl (".repeat(22),
        ")".repeat(22)
    );
    let out = check("walk-steps", &text);
    assert!(out.contains("It did not look at every field: to see which of them are records took more than 1000000 steps of computing."), "{out}");
}

/// A goal that `omega` does not read is printed with its calls folded, which may show nothing of what it says. So the refusal also says what the
/// goal computes to, and what that is stuck on.
#[test]
fn a_goal_that_is_not_read_is_shown_as_it_computes() {
    let text = "data Chk : Type 1 where\n  fine : Chk\n  need : Type 0 → Chk\n\n\
         data One : Type 0 where\n  one : One\n\n\
         abbrev Dom : Chk → Type 0\nDom fine = One\nDom (need P) = P\n\n\
         record Asks : Type 1 where\n  asks : ℕ → Type 0\n\n\
         abbrev k-sub : ℕ → Asks\nk-sub b = record { asks = λ a. Dom (need (b ≤ a)) }\n\n\
         abbrev k-eq : ℕ → Asks\nk-eq b = record { asks = λ a. Dom fine }\n\n\
         Sealed : ℕ → Type 0\nSealed n = zero ≤ n\n\n\
         abbrev k-sealed : ℕ → Asks\nk-sealed b = record { asks = λ a. Dom (need (Sealed a)) }\n\n\
         read : (a b : ℕ) → b ≤ a → (k-sub b).asks a\nread a b h = omega arith\n\n\
         nothing-asked : (a b : ℕ) → (k-eq b).asks a\nnothing-asked a b = omega arith\n\n\
         stuck : (a b : ℕ) → (k-sealed b).asks a\nstuck a b = omega arith\n\n\
         as-it-stands : One\nas-it-stands = omega arith\n\n\
         abbrev k-both : ℕ → Asks\nk-both b = record { asks = λ a. Dom (need ((b ≤ a) × (zero < suc a))) }\n\n\
         a_pair : (a b : ℕ) → b ≤ a → (k-both b).asks a\na_pair a b h = omega arith\n\n\
         on-a-variable : (c : Chk) → Dom c\non-a-variable c = omega arith\n\n\
         Hidden : ℕ → Chk\nHidden n = fine\n\n\
         further-in : (a : ℕ) → Dom (Hidden a)\nfurther-in a = omega arith\n\n\
         abbrev IsLess : Ordering → Type 0\nIsLess Ordering.lt = One\nIsLess Ordering.eq = One\nIsLess Ordering.gt = One\n\n\
         on-the-native : (a b : ℕ) → IsLess (compare a b)\non-the-native a b = omega arith\n";
    let text = format!("from Prim.Native.Nat use compare, Ordering\n\n{text}");
    let out = check("computes", &text);
    assert!(!out.contains("in `read`"), "{out}");
    assert!(
        out.contains("`omega` does not read the goal: it is the data type `One`. The goal is `(k-eq b).asks a`, which computes to `One`."),
        "{out}"
    );
    assert!(
        out.contains("`omega` does not read the goal: it is stuck on `Sealed`, which does not unfold here. If this module may unfold `Sealed`, name it on an `unfolding` line under the signature; if not, use a lemma about it. The goal is `(k-sealed b).asks a`, which computes to `Sealed a`."),
        "{out}"
    );
    // (a pair of statements is proved part by part)
    assert!(!out.contains("in `a_pair`"), "{out}");
    // A stuck eliminator is shown as the call that it came of: the head form is another term and the same print, and is not said twice.
    assert!(
        out.contains("it is stuck on the variable `c`. It computes once `c` is split into its cases. The goal is `Dom c`.")
            && !out.contains("which computes to `Dom c`"),
        "{out}"
    );
    // The abstract definition is named wherever in the spine it stands.
    assert!(
        out.contains("it is stuck on `Hidden`, which does not unfold here.")
            && out.contains("The goal is `Dom (Hidden a)`."),
        "{out}"
    );
    // A native operation unfolds nowhere: there a rule is the cure, and no `unfolding` line.
    assert!(
        out.contains("it is stuck on the native operation `compare`, which computes at literals alone. List a rule that says what the statement means: `omega lemma`. The goal is `IsLess (compare a b)`.")
            && !out.contains("unfolding compare"),
        "{out}"
    );
    // (a goal that is its own head form is printed once)
    assert!(
        out.contains("The goal is `One`.") && !out.contains("`One`, which computes to"),
        "{out}"
    );
}

/// A goal that is stuck on a definition of the module gets a trial run with it unfolded.
#[test]
fn a_shut_goal_gets_a_trial_run() {
    let text =
        "Below : ℕ → Type 0\nBelow a = a ≤ a + 1\n\nt : (a : ℕ) → Below a\nt a = omega arith\n";
    let out = check("shut-goal", text);
    assert!(out.contains("write the line `unfolding Below`"), "{out}");
}

/// Texts in the manner of Agda or Lean: each refusal names a cure, and the text that takes the cure is admitted over the libraries.
#[test]
fn a_newcomers_refusal_names_a_cure_that_is_admitted() {
    let uses = "from std.Path use refl, ap, sym, ◌∙◌, conn_and, path_j, PathP\nfrom std.List use List, ◌∷◌\nfrom std.Identity use id_to_path\nfrom std.Int use ℤ, pos, neg_ℤ
from std.Bool use Bool, cond\nfrom native.Nat use zero-add, suc-add\nfrom native.Numerals use unary_clauses\n
data V : ℕ → Type 0 where\n  nil : V zero\n  cons : {n : ℕ} → V n → V (suc n)\n\nf : ℕ → ℕ\nf n = n\n\n";
    let rows = [
        (
            "t : (n : ℕ) → V (#) → ℕ\nt n (cons v) = n",
            "n + 1",
            "write `suc n`",
            "suc n",
        ),
        (
            "t : (n : ℕ) {k : ℕ} → V k → Id _ k (n + 1) → ℕ\nt n (cons v) e = n\nt n nil e = #",
            "elim e [ ]",
            "`absurd grind`",
            "absurd grind",
        ),
        (
            "t : (n : ℕ) (l : List ℕ) → Id _ ((n + 1) ∷ l) (0 ∷ l) → ℕ\nt n l e = #",
            "elim e [ ]",
            "`id_to_path e`",
            "absurd (grind (id_to_path e))",
        ),
        (
            "t : (m n : ℕ) → V (m + n) → V (suc m + n)\nt m n v = #",
            "cons v",
            "`suc-add`",
            "simp (unary_clauses, zero-add, suc-add) (cons v)",
        ),
        (
            "t : (x y : ℕ) (p : x ≡ y) → PathP (λ i. x ≡ p i) refl p\nt x y p i j = #",
            "p (i ∧ j)",
            "`conn_and p i j`",
            "conn_and p i j",
        ),
        (
            "t : (x y : ℕ) → x ≡ y → y ≡ x\nt x y p = #",
            "J ℕ x (λ y _. y ≡ x) refl y p",
            "`path_j`",
            "path_j (λ y _. y ≡ x) refl p",
        ),
        (
            "data T (A : Type 0) : Type 0 where\n  a b : T A\n  p q : a ≡ b\n  t : #",
            "p ≡ q",
            "`(k i : 𝕀) → T … [",
            "(k i : 𝕀) → T A [ k = 0 ↦ p i | k = 1 ↦ q i | i = 0 ↦ a | i = 1 ↦ b ]",
        ),
        (
            "data T : Type 0 where\n  t : #",
            "IsProp T",
            "→ x ≡ y`",
            "(x y : T) → x ≡ y",
        ),
        ("t : ℤ\nt = #", "-5", "`neg_ℤ (pos 5)`", "neg_ℤ (pos 5)"),
        (
            "t : Bool → ℕ → ℕ → ℕ\nt c a b = #",
            "if c then a else b",
            "`cond c a b`",
            "cond c a b",
        ),
        (
            "t : (x y : ℕ) → x ≡ y → suc x ≡ suc x\nt x y p = #",
            "cong suc (trans p (symm p))",
            "`ap f p`",
            "ap suc (p ∙ sym p)",
        ),
        (
            "t : ℕ\nt = #",
            "let k : ℕ → ℕ\n      k x = x in k 0",
            "= λ x. e in t`",
            "let k : ℕ → ℕ = λ x. x in k 0",
        ),
        ("# : ℕ\n# = 0", "_", "give it a name", "t"),
        (
            "t : (n : ℕ) → f n ≡ n\n#",
            "t n = simp f",
            "`unfolding` line",
            "unfolding f\nt n = refl",
        ),
        (
            "t : (n : ℕ) → f n ≡ n\n#",
            "t n = rw f",
            "`unfolding` line",
            "unfolding f\nt n = refl",
        ),
