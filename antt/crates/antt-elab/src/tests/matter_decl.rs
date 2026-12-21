// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings that `elab/decl.rs` makes, each on a real text: what a Rust caller gets, field by field. EVERY FIELD IS ASSERTED, through the report's `matter`: nothing else reads those that
//! no word prints. Each text also goes through old beside new (`ElabError::of_checked`) and the audits of the message, which run where its words are asked for.

use super::renumbered;
use crate::message::{Door, Since};
use crate::session::{CheckOptions, Checked, check_file_with};
use serde_json::{Value, json};

fn check(src: &str) -> Checked {
    let src: &'static str = Box::leak(src.to_string().into_boxed_str());
    antt_terms::with_large_stack(move |stack| check_file_with(src, CheckOptions::on(stack)))
}

/// What is being declared, or bound, as the report's `matter` has a name: it has no whole name.
pub(super) fn bare(spelled: &str) -> Value {
    json!({ "spelled": spelled })
}

/// An admitted item of the module that a lone text is.
pub(super) fn admitted(spelled: &str) -> Value {
    json!({ "spelled": spelled, "whole": format!("scratch.T.{spelled}"), "module": "scratch.T" })
}

/// The `matter` of `e`, an error of `text`, as `antt report` writes it (`report::matter_json`), but that a place is the text that stands there, and a term its text.
pub(super) fn in_the_report(e: &crate::elab::error::ElabError, text: &str) -> Value {
    let mut o = json!({});
    crate::report::terms_json(&mut o, &e.message);
    crate::report::matter_json(&mut o, &e.message, &|at| json!(at.text(text)));
    let (terms, mut matter) = (o["terms"].take(), o["matter"].take());
    fn by_their_texts(value: &mut Value, terms: &Value) {
        if let Some(k) = value.get("term").and_then(Value::as_u64) {
            *value = terms[k as usize]["text"].clone();
        } else if let Some(fields) = value.as_object_mut() {
            fields.values_mut().for_each(|v| by_their_texts(v, terms));
        } else if let Some(items) = value.as_array_mut() {
            items.iter_mut().for_each(|v| by_their_texts(v, terms));
        }
    }
    by_their_texts(&mut matter, &terms);
    matter
}

/// The first error of the last declaration of `text` that has one; `Err`: there is none, and why.
pub(super) fn first_error(text: &str) -> Result<crate::elab::error::ElabError, String> {
    let checked = check(text);
    if let Some(e) = &checked.stopped {
        return Err(format!("stopped: {}", e.words()));
    }
    let mut refused = checked.decls.iter().rev().filter_map(|d| d.errors.first());
    refused
        .next()
        .cloned()
        .ok_or_else(|| "accepted".to_string())
}

/// That error of `text`: the text at its place, and its matter ([`in_the_report`]).
pub(super) fn found(text: &str) -> Result<(String, Value), String> {
    let e = first_error(text)?;
    let words = e.words().into_owned();
    let Some(matter) = e.message.matter() else {
        return Err(format!("no matter: {words}"));
    };
    assert_eq!(matter.kind(), e.kind, "{words}");
    assert_eq!(e.message.since(), Since::Whole, "{words}");
    let mut json = in_the_report(&e, text);
    // (held by `tactics::a_call_that_went_without_a_blank_says_first_what_to_write`, as the words are)
    if json["added"][0]["form"] == "what-no-tactic-chooses" && json["added"][1].is_null() {
        json.as_object_mut().expect("fields").remove("added");
    }
    Ok((e.span.text(text).to_string(), json))
}

pub(super) fn past_what_to_write(words: String) -> String {
    let rest = words
        .split_once(", which no tactic chooses")
        .and_then(|it| it.1.split_once("; "));
    rest.map_or_else(|| words.clone(), |it| it.1.to_string())
}

/// Whether `found` is what is `wanted`; of a string that is wanted as `abc…`, whether it begins so. Where `…` alone is wanted, anything but `null` agrees.
fn agrees(wanted: &Value, found: &Value) -> bool {
    match (wanted, found) {
        (Value::String(w), _) if w == "…" => !found.is_null(),
        (Value::String(w), Value::String(f)) => match w.strip_suffix('…') {
            Some(begins) => renumbered(f).starts_with(&renumbered(begins)),
            None => renumbered(w) == renumbered(f),
        },
        (Value::Array(w), Value::Array(f)) => {
            w.len() == f.len() && w.iter().zip(f).all(|(w, f)| agrees(w, f))
        }
        (Value::Object(w), Value::Object(f)) => {
            w.len() == f.len() && (w.iter()).all(|(k, w)| f.get(k).is_some_and(|f| agrees(w, f)))
        }
        _ => wanted == found,
    }
}

/// Holds each row, a text with the place of its error ([`first_error`]) and that error's matter, and tells of all that fail together. (Of a text that is wanted as `abc…` only the beginning is held, and of `…` nothing: the place of an
/// application whose first or last part stands in brackets begins or ends inside the bracket, which is nothing to pin.)
pub(super) fn hold(rows: &[(&str, &str, Value)]) {
    let mut wrong = Vec::new();
    for (text, at, matter) in rows {
        match found(text) {
            Ok((found_at, found))
                if agrees(&json!(at), &json!(found_at)) && agrees(matter, &found) => {}
            Ok((found_at, found)) => wrong.push(format!(
                "{text}\n  wanted at `{at}` {matter}\n  found  at `{found_at}` {found}"
            )),
            Err(why) => wrong.push(format!("{text}\n  wanted at `{at}` {matter}\n  {why}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Holds THE WORDS of the rows that [`hold`] holds the data of: `said` is, in the rows' order, the whole of what each row's error says was found, in antt's syntax, without its advice. Other tests hold parts of
/// such sentences. Once the expression that made a message before is deleted (docs/elaborator/messages-as-data.md, section 6), nothing else holds one whole. It tells of all that fail together, each as a Rust string.
pub(super) fn hold_words(rows: &[(&str, &str, Value)], said: &[&str]) {
    let found: Vec<String> = (rows.iter())
        .map(|(text, ..)| match first_error(text) {
            Ok(e) => past_what_to_write(e.message.finding()),
            Err(why) => format!("NO ERROR: {why}"),
        })
        .collect();
    let wrong: Vec<String> = (0..found.len().max(said.len()))
        .filter(|i| found.get(*i).map(|it| renumbered(it)) != said.get(*i).map(|it| renumbered(it)))
        .map(|i| {
            format!(
                "SAID {i} {:?},",
                found.get(i).map_or("(no such row)", String::as_str)
            )
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "these rows say something else:\n{}",
        wrong.join("\n")
    );
}

/// [`hold_words`] for one text with many declarations: `said` has, for EACH declaration of `text` that has an error, in the text's order, its name and the whole of what its first error says was found.
pub(super) fn hold_said(text: &str, said: &[(&str, &str)]) {
    let checked = check(text);
    if let Some(e) = &checked.stopped {
        panic!("stopped: {}", e.words());
    }
    let found: Vec<(&str, String)> = (checked.decls.iter())
        .filter_map(|d| {
            Some((
                d.name.as_str(),
                past_what_to_write(d.errors.first()?.message.finding()),
            ))
        })
        .collect();
    let same = found.len() == said.len()
        && (found.iter().zip(said))
            .all(|((n, f), (name, s))| n == name && renumbered(f) == renumbered(s));
    let all: Vec<String> = (found.iter())
        .map(|(name, f)| format!("SAID ({name:?}, {f:?}),"))
        .collect();
    assert!(
        same,
        "the declarations that have an error say:\n{}",
        all.join("\n")
    );
}

pub(super) const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

pub(super) const PATH: &str = "infix 4 ◌≡◌\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = Path A a b\n\n";

/// `data S` with a point `base` and then the constructor `c` of the type `ty`.
fn s_with(ty: &str) -> String {
    format!("{NAT}data S : Type 0 where\n  base : S\n  c : {ty}\n")
}

/// `data S` with a point, a successor, an infinitary constructor and a loop, and then a path constructor over a field `f : ℕ → S` whose face at `i = 0` is `face`.
fn s_with_the_face(face: &str) -> String {
    format!(
        "{NAT}data S : Type 0 where\n  base : S\n  next : S → S\n  sup : (ℕ → S) → S\n  loop : (j : 𝕀) → S [ j = 0 ↦ base | j = 1 ↦ base ]\n  c : (f : ℕ → S) (i : 𝕀) → S [ i = 0 ↦ {face} | i = 1 ↦ base ]\n"
    )
}

/// `data Fam : ℕ → Type 0` with a point at `zero`, and then a path constructor whose face at `i = 0` is `face`.
fn fam_with_the_face(face: &str) -> String {
    format!(
        "{NAT}data Fam : ℕ → Type 0 where\n  v0 : Fam zero\n  c : (i : 𝕀) → Fam zero [ i = 0 ↦ {face} | i = 1 ↦ v0 ]\n"
    )
}

/// A constructor's dimensions out of their place.
#[test]
fn a_constructors_dimensions_out_of_place() {
    hold(&[
        (
            &s_with("{i : 𝕀} → S"),
            "𝕀",
            json!({ "code": "dimension-not-explicit", "binder": bare("i"), "written": { "form": "implicit" }, "is_a_dimension": true }),
        ),
        // (the sentence speaks of a dimension; what is not explicit is a field after one)
        (
            &s_with("(i : 𝕀) {x : ℕ} → S"),
            "ℕ",
            json!({ "code": "dimension-not-explicit", "binder": bare("x"), "written": { "form": "implicit" }, "is_a_dimension": false }),
        ),
        (
            &s_with("𝕀 → S"),
            "S",
            json!({ "code": "dimension-not-named", "dimension_at": "𝕀" }),
        ),
        (
            &s_with("(i k : 𝕀) → (j : 𝕀) → S [ j = 0 ↦ base ]"),
            "(j : 𝕀) → S [ j = 0 ↦ base ]",
            json!({ "code": "dimensions-in-several-telescopes", "outer": [bare("i"), bare("k")], "inner": [bare("j")] }),
        ),
        (
            &s_with("(i j : 𝕀) → S"),
            "S",
            json!({ "code": "dimensions-without-a-boundary", "dimensions": [bare("i"), bare("j")] }),
        ),
        (
            &s_with("(i : 𝕀) → (S [ i = 0 ↦ base ])"),
            "S [ i = 0 ↦ base ]",
            json!({ "code": "boundary-in-parentheses", "dimensions": [bare("i")] }),
        ),
    ]);
}

/// The three places that find a field after a dimension: in the dimension's own telescope, after its arrow, and inside the line of an extension type.
#[test]
fn a_field_after_a_dimension() {
    let after = |dimension: &str| json!({ "code": "field-after-a-dimension", "dimension": bare(dimension), "dimension_at": dimension });
    hold(&[
        (&s_with("(i : 𝕀) (x : ℕ) → S"), "ℕ", after("i")),
        (&s_with("(k : 𝕀) → (x : ℕ) → S"), "(x : ℕ) → S", after("k")),
        (
            &s_with("(j : 𝕀) → ((x : ℕ) → S) [ j = 0 ↦ λ x. base ]"),
            "(x : ℕ) → S",
            after("j"),
        ),
    ]);
}

/// What a constructor's type ends in, where that is not its target.
#[test]
fn what_a_constructors_type_ends_in() {
    let comp = "Comp : (A : Type 0) → A → A → Type 0\nComp A a b = (i : 𝕀) → same A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ndata S : Type 0 where\n  base : S\n  c : Comp S base base\n";
    let same = "abbrev same : Type 0 → Type 0\nsame X = X\n\n";
    let definition = |why: &str| json!({ "code": "constructor-ends-in-a-definition", "definition": admitted("Comp"), "declared": bare("S"), "why": { "form": why } });
    hold(&[
        // (its family is computed from its argument)
        (
            &format!(
                "data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\nabbrev {}",
                comp.replace(
                    "same A [ i = 0 ↦ a | i = 1 ↦ b ]",
                    "Box A [ i = 0 ↦ box a | i = 1 ↦ box b ]"
                )
            ),
            "Comp S base base",
            definition("family-computed"),
        ),
        // (a definition that is no `abbrev` is sealed, and is not looked through)
        (
            &format!("{same}{comp}"),
            "Comp S base base",
            definition("sealed"),
        ),
        (
            &format!("{PATH}data S : Type 0 where\n  base : S\n  c : base ≡◌\n"),
            "base ≡◌",
            json!({ "code": "constructor-ends-in-a-section", "operator": admitted("◌≡◌"), "declared": bare("S") }),
        ),
        (
            &s_with("S → ℕ"),
            "ℕ",
            json!({ "code": "constructor-ends-in-another-item", "head": admitted("ℕ"), "head_is": { "form": "data-type" }, "declared": bare("S") }),
        ),
        (
            &format!("{NAT}record R : Type 0 where\n  f : ℕ\n\ndata S : Type 0 where\n  c : R\n"),
            "R",
            json!({ "code": "constructor-ends-in-another-item", "head": admitted("R"), "head_is": { "form": "record" }, "declared": bare("S") }),
        ),
        (
            "data S (A : Type 0) : Type 0 where\n  c : A\n",
            "A",
            json!({ "code": "constructor-does-not-end-in-its-type", "declared": bare("S"), "mentions_a_declared_type": false }),
        ),
        (
            &s_with("ℕ → ℕ × S"),
            "ℕ × S",
            json!({ "code": "constructor-does-not-end-in-its-type", "declared": bare("S"), "mentions_a_declared_type": true }),
        ),
        (
            "data S (A : Type 0) : Type 0 where\n  end : A → S A\n  seg : (a : A) → (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ a ]\n",
            "A",
            json!({ "code": "path-constructor-in-another-type", "declared": bare("S"), "mentions_a_declared_type": false }),
        ),
        (
            &s_with("(i : 𝕀) → (S × S) [ ]"),
            "S × S",
            json!({ "code": "path-constructor-in-another-type", "declared": bare("S"), "mentions_a_declared_type": true }),
        ),
        (
            "mutual\n  data Node : Type 0 where\n    leaf : Node\n    weird : Chain\n  data Chain : Type 0 where\n    stop : Chain\n",
            "Chain",
            json!({ "code": "constructor-ends-in-a-sibling", "declared_under": bare("Node"), "ends_in": bare("Chain") }),
        ),
        (
            &format!(
                "{PATH}{NAT}data W : ℕ → ℕ → Type 0 where\n  pt : (n : ℕ) → W n n\n  lp : (n : ℕ) → pt n ≡ pt n\n"
            ),
            "pt n ≡ pt n",
            json!({ "code": "family-of-a-path-constructor-left-implicit", "declared": bare("W"), "indices": 2 }),
        ),
    ]);
}

/// A target `X p̄ ē` that is not as the declaration gives it, and a recursive field's binder.
#[test]
fn a_target_that_is_not_as_declared() {
    let target = |indices: usize, fault: Value| json!({ "code": "target-not-as-declared", "sort": bare("T"), "indices": indices, "fault": fault });
    hold(&[
        (
            "data T (A B : Type 0) : Type 0 where\n  c : T A\n",
            "T A",
            target(0, json!({ "form": "parameter", "nth": 2 })),
        ),
        (
            &format!("{NAT}data T : ℕ → ℕ → Type 0 where\n  c : T zero\n"),
            "T zero",
            target(2, json!({ "form": "indices", "given": 1, "named": false })),
        ),
        (
            &format!("{NAT}data T : ℕ → Type 0 where\n  c : T {{n = zero}}\n"),
            "T {n = zero}",
            target(1, json!({ "form": "indices", "given": 1, "named": true })),
        ),
        (
            &format!(
                "{NAT}data F (n : ℕ) : Type 0 where\n\ndata T : {{n : ℕ}} → F n → Type 0 where\n  c : T {{n = zero}}\n"
            ),
            "T {n = zero}",
            target(1, json!({ "form": "indices", "given": 1, "named": true })),
        ),
        (
            "data T {ℓ} (A : Type ℓ) : Type ℓ where\n  c : T {ℓ} A\n",
            "T {ℓ}",
            json!({ "code": "target-takes-no-levels", "sort": bare("T") }),
        ),
        (
            &format!("{NAT}data T (A B : Type 0) : Type 0 where\n  c : T A ℕ\n"),
            "ℕ",
            json!({ "code": "parameter-of-a-target-not-uniform", "nth": 2 }),
        ),
        (
            &format!("{NAT}data T : Type 0 where\n  c : ({{n : ℕ}} → T) → T\n"),
            "ℕ",
            json!({ "code": "binder-of-a-recursive-field-not-explicit", "binder": bare("n"), "written": { "form": "implicit" } }),
        ),
    ]);
}

/// An earlier constructor in a face, with another number of arguments or of names bound than it has: the three places of the one finding, and the two of the other.
#[test]
fn an_earlier_constructors_arity_in_a_face() {
    let arity = |constructor: &str, fields: usize, dimensions: usize, given: usize| json!({ "code": "arguments-of-a-constructor-in-a-face", "constructor": bare(constructor), "fields": fields, "dimensions": dimensions, "given": given });
    let binds = json!({ "code": "infinitary-field-binds-too-many", "constructor": bare("sup"), "nth_field": 1, "arguments": 1, "bound": 2 });
    hold(&[
        (&s_with_the_face("next"), "next", arity("next", 1, 0, 0)),
        (
            &s_with_the_face("base base base"),
            "base base base",
            arity("base", 0, 0, 2),
        ),
        (&s_with_the_face("loop"), "loop", arity("loop", 0, 1, 0)),
        (
            &s_with_the_face("sup (λ m n. base)"),
            "λ m n. base",
            binds.clone(),
        ),
        (
            &s_with_the_face("sup (λ m. λ n. base)"),
            "λ m. λ n. base",
            binds,
        ),
    ]);
}

/// What a face cannot be.
#[test]
fn what_a_face_cannot_be() {
    let s = json!([bare("S")]);
    hold(&[
        (
            &s_with_the_face("sup (hcom 0 1 base [ ])"),
            "hcom 0 1 base [ ]",
            json!({ "code": "composition-short-of-the-arguments-of-a-field", "constructor": bare("sup"), "nth_field": 1, "arguments": 1, "bound": 0 }),
        ),
        (
            &s_with_the_face("(hcom 0 1 base [ ]) base"),
            "…",
            json!({ "code": "composition-applied-in-a-face", "coercion": false, "arguments": 1 }),
        ),
        (
            &fam_with_the_face("(fcoe 0 1 (z. Fam zero) v0) v0 v0"),
            "…",
            json!({ "code": "composition-applied-in-a-face", "coercion": true, "arguments": 2 }),
        ),
        (
            &s_with_the_face("coe 0 1 (z. S) base"),
            "coe 0 1 (z. S) base",
            json!({ "code": "coe-in-a-face-without-indices", "position": bare("S") }),
        ),
        (
            &s_with_the_face("fcoe 0 1 (z. S) base"),
            "fcoe 0 1 (z. S) base",
            json!({ "code": "coe-in-a-face-without-indices", "position": bare("S") }),
        ),
        (
            &fam_with_the_face("fcoe 0 1 (z. ℕ) v0"),
            "ℕ",
            json!({ "code": "coe-in-a-face-along-another-type", "declared": [bare("Fam")], "position": bare("Fam") }),
        ),
        (
            &format!(
                "{NAT}mutual\n  data A : ℕ → Type 0 where\n    a0 : A zero\n    c : (i : 𝕀) → A zero [ i = 0 ↦ fcoe 0 1 (z. B zero) a0 | i = 1 ↦ a0 ]\n  data B : ℕ → Type 0 where\n    b0 : B zero\n"
            ),
            "B zero",
            json!({ "code": "coe-in-a-face-leaves-its-sort", "position": bare("A"), "line_in": bare("B") }),
        ),
        (
            &s_with_the_face("com 0 1 (k. S) base [ ]"),
            "com 0 1 (k. S) base [ ]",
            json!({ "code": "com-in-a-face", "position": bare("S"), "indices": 0 }),
