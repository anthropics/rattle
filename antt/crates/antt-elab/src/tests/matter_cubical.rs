// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cubical findings, each on a real text, as `tests/matter_decl.rs` holds those of declarations: the error's place, and every field of the report's `matter`.

use super::matter_decl::{NAT, admitted, bare, first_error, hold};
use serde_json::{Value, json};

/// `ℕ`, `Bool`, two functions with implicit arguments that a λ's binder leaves open, equivalences, and two indexed families.
fn with(text: &str) -> String {
    format!(
        "{NAT}data Bool : Type 0 where\n  true false : Bool\n\n\
         abbrev app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\n\
         abbrev app1 : {{A : Type 0}} {{B : Type 1}} → (A → B) → A → B\napp1 f a = f a\n\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Path B (f a) b\n\n\
         abbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
         abbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\n\
         data Fam : ℕ → Type 0 where\n  v0 : Fam zero\n\n\
         data Bx (A : Type 0) : ℕ → Type 0 where\n  bx : Bx A zero\n\n{text}\n"
    )
}

/// The metavariable `?0` that stands for the implicit `{A}` of `head`, as `clauses::Open` is written.
fn the_implicit_a_of(head: &str) -> Value {
    json!({
        "shown_as": "?0",
        "stands_for": { "a_part": false, "of": { "form": "implicit", "binder": bare("A"), "head": bare(head) } },
        "introduced_at": format!("{head} (λ…"),
    })
}

/// The metavariable `?0` that stands for a blank.
fn the_blank() -> Value {
    json!({ "shown_as": "?0", "stands_for": { "a_part": false, "of": { "form": "blank" } }, "introduced_at": "_" })
}

/// `clauses::Undetermined` of a metavariable that waits for no other.
fn undetermined(which: Value) -> Value {
    json!({ "which": which, "waits_for": null, "decided_by": { "not_yet_data": "what-decides-a-metavariable" } })
}

/// `clauses::Undetermined` of `?2`, the term `y` that waits for its type, which waits for the blank `?0`.
fn waits_for_the_blank() -> Value {
    json!({
        "which": { "shown_as": "?2", "stands_for": { "a_part": false, "of": { "form": "term-that-waits", "written": "y" } }, "introduced_at": "y" },
        "waits_for": the_blank(),
        "decided_by": { "not_yet_data": "what-decides-a-metavariable" },
    })
}

/// What alone makes the type a pretype is that it is a type of lines (`clauses::OnlyLines`).
fn lines() -> Value {
    json!({ "form": "lines" })
}

/// A variable where a dimension or a cofibration is read.
#[test]
fn a_variable_that_is_no_dimension_and_no_cofibration() {
    hold(&[
        (
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n = 0 ↦ _. zero ]"),
            "n = 0",
            json!({ "code": "interval-variable-expected", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n ↦ _. zero ]"),
            "n",
            json!({ "code": "cofibration-variable-expected", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ i. hcom 0 1 zero [ i = 0 ↦ _. zero ]) zero"),
            "i = 0",
            json!({ "code": "interval-variable-of-an-open-type", "waits_on": the_implicit_a_of("app") }),
        ),
        (
            &with("t : Type 0\nt = app1 (λ φ. [ φ ] → ℕ) zero"),
            "[ φ ]",
            json!({ "code": "cofibration-variable-of-an-open-type", "waits_on": the_implicit_a_of("app1") }),
        ),
        // (while a later field's type is read, a recursive field is no variable of the kernel's context)
        (
            &format!(
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x = 0 ↦ zero ]) → S\n"
            ),
            "x = 0",
            json!({ "code": "not-an-interval-variable" }),
        ),
        (
            &format!(
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x ↦ zero ]) → S\n"
            ),
            "x",
            json!({ "code": "not-a-cofibration-variable" }),
        ),
    ]);
}

/// An extension type's family and faces.
#[test]
fn an_extension_types_family_and_faces() {
    let written = |face: &str| json!({ "face": face, "dimensions": [bare("i")], "family": { "form": "as-written", "text": "ℕ → ℕ" }, "body": "λ n. n" });
    hold(&[
        (
            &with("T : Type 0\nT = (i : 𝕀) → 𝕀 [ ]"),
            "𝕀",
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "interval" }, "only_lines": null }),
        ),
        (
            &with("T : Type 0\nT = (i : 𝕀) → ((j : 𝕀) → ℕ) [ ]"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("T : Type 0\nT = (i : 𝕀) → ℕ [ i = 0 ∧ i = 1 ↦ zero ]"),
            "i = 0 ∧ i = 1",
            json!({ "code": "dead-face-of-an-extension-type", "face": "i = 0 ∧ i = 1" }),
        ),
        (
            &with("T : (φ : 𝔽) → Type 0\nT φ = (i : 𝕀) → (ℕ → ℕ) [ φ ↦ λ n. n ]"),
            "φ",
            json!({ "code": "face-mentions-a-cofibration-variable", "written": written("φ") }),
        ),
        (
            &with("T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ k = 0 ↦ λ n. n ]"),
            "k = 0",
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": false, "written": written("k = 0") }),
        ),
        (
            &with(
                "T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ ∀ j. (j = 0 ∨ k = 0) ↦ λ n. n ]",
            ),
            "∀ j. (j = 0 ∨ k = 0)",
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": true, "written": written("k = 0") }),
        ),
    ]);
}

/// A system that does not cover what it must.
#[test]
fn a_system_that_does_not_cover() {
    hold(&[
        (
            &with("t : (i : 𝕀) → ℕ\nt i = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-the-context", "together": "i = 0" }),
        ),
        (
            &with("t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ ]"),
            "[ ]",
            json!({ "code": "empty-system-at-a-partial-type", "needed": "i = 0" }),
        ),
        (
            &with("t : (i j : 𝕀) → [ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-a-partial-type", "needed": "j = 0" }),
        ),
        (
            &with("t : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ∨ k = 0 ] → ℕ\nt i j k = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-branches-of-a-partial-type", "needed": "i = 0 ∨ (j = 0 ∨ k = 0)", "bare": ["j = 0", "k = 0"] }),
        ),
        (
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ i = 0 ↦ zero ]"),
            "[ i = 0 ↦ zero ]",
            json!({ "code": "faces-do-not-cover-where-one-must-be-defined", "needed": null }),
        ),
        (
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ ]"),
            "[ ]",
            json!({ "code": "empty-system-where-one-must-be-defined", "needed": null }),
        ),
    ]);
}

/// V types, `vin` and `vproj`.
#[test]
fn v_types_and_their_elements() {
    hold(&[
        (
            &with("T : (e : ℕ) (j : 𝕀) → Type 0\nT e j = V j ℕ ((i : 𝕀) → ℕ) e"),
            "(i : 𝕀) → ℕ",
            json!({ "code": "b-of-a-v-type-in-no-universe", "b_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e\nt e j k = vin k zero (e.0 zero)"),
            "k",
            json!({ "code": "vin-at-another-dimension", "written": "k", "of_the_type": "j" }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e → ℕ\nt e j k y = vproj k y e"),
            "k",
            json!({ "code": "vproj-at-another-dimension", "written": "k", "of_the_type": "j" }),
        ),
        (
            &with("t : ℕ\nt = vin 0 zero zero"),
            "vin 0 zero zero",
            json!({ "code": "vin-at-no-v-type", "expected": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ x. zero) (vin 0 zero zero)"),
            "vin 0 zero zero",
            json!({ "code": "vin-at-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) → ℕ\nt e = vproj 0 zero e"),
            "zero",
            json!({ "code": "vproj-of-no-v-type", "actual": "ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = app (λ v. vproj 0 v zero) _"),
            "v",
            json!({ "code": "vproj-of-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
        ),
        (
            &with("t : (e : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e\nt e j = vin j zero zero"),
            "zero",
            json!({ "code": "second-component-of-a-vin", "face": "j = 0", "want": "e.0 0", "got": "0", "reason": [] }),
        ),
        (
            &with("t : (e f : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e → ℕ\nt e f j y = vproj j y f"),
            "vproj j y f",
            json!({ "code": "equivalence-of-a-vproj-is-another", "given": "f", "of_the_type": "e", "reason": [] }),
        ),
    ]);
}

/// Compositions and coercions: their lines, where they land, their tubes.
#[test]
fn compositions_and_coercions() {
    hold(&[
        (
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = coe 0 1 (i. (j : 𝕀) → ℕ) l"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "line-of-a-coe-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = com 0 1 (i. (j : 𝕀) → ℕ) l [ ]"),
            "(j : 𝕀) → ℕ",
            json!({ "code": "line-of-a-com-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
        ),
        (
            &with("t : Bool\nt = com 0 1 (i. ℕ) zero [ ]"),
            "com 0 1 (i. ℕ) zero [ ]",
            json!({ "code": "com-lands-elsewhere", "actual": "ℕ", "expected": "Bool", "reason": [] }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt = hcom 0 1 (λ i. zero) [ ]"),
            "hcom 0 1 (λ i. zero) [ ]",
            json!({ "code": "hcom-in-a-pretype", "expected": "𝕀 → ℕ", "only_lines": lines() }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ k. suc zero ]"),
            "suc zero",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "1", "start": "k = 0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("t : (i : 𝕀) → ℕ\nt i = com 0 1 (_. ℕ) zero [ i = 0 ↦ _. suc zero ]"),
            "suc zero",
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "com" }, "face": "i = 0", "got": "1", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with(
                "t : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero | j = 0 ↦ suc zero ]",
            ),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "system" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
        (
            &with("T : Type 0\nT = (i j : 𝕀) → ℕ [ i = 0 ↦ zero | j = 0 ↦ suc zero ]"),
            "suc zero",
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "extension-type" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
        ),
    ]);
}

/// A pair at a composite type.
#[test]
fn a_pair_at_a_composite_type() {
    let t1 = "abbrev T1 : 𝕀 → Type 0\nT1 i = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ ]\n\n";
    hold(&[
        (
            &with(&format!(
                "{t1}t : (i : 𝕀) → T1 i\nt i = (zero , zero , zero)"
            )),
            "(zero , zero , zero)",
            json!({ "code": "tuple-at-a-composite-type", "components": 3 }),
        ),
        (
            &with(&format!(
                "{t1}t : (i : 𝕀) → T1 i\nt i = ([ i = 0 ↦ suc zero ] , zero)"
            )),
            "([ i = 0 ↦ suc zero ] , zero)",
            json!({ "code": "cap-of-a-pair-at-a-composite-type", "face": "i = 0", "want": "1", "got": "0", "reason": [] }),
        ),
        // (the cap is stuck on a blank, so that whether it is each side coerced back waits, and the two sides are compared)
        (
            &with(
                "abbrev pick3 : ℕ → ℕ → ℕ\npick3 zero m = m\npick3 (suc k) m = zero\n\n\
                 abbrev T2 : 𝕀 → 𝕀 → Type 0\nT2 i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\n\
                 abbrev kT : (i j : 𝕀) → T2 i j → (c : ℕ) → Path ℕ c zero → ℕ\nkT i j x c e = zero\n\n\
                 t : (m : ℕ) → 𝕀 → 𝕀 → ℕ\nt m = λ i j. let c : ℕ = _ in kT i j ([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m) c (λ _. zero)",
            ),
            "([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m)",
            json!({ "code": "sides-of-a-pair-at-a-composite-type-disagree", "face": "j = 0", "earlier": "i = 0", "got": "m", "want": "suc m", "reason": [] }),
        ),
    ]);
}

/// `fcoe` and `tcoe`.
#[test]
fn the_two_coercions_of_a_data_type() {
    hold(&[
        (
            &with("t : (ℕ → ℕ) → ℕ → ℕ\nt f = fcoe 0 1 (z. ℕ → ℕ) f"),
            "ℕ → ℕ",
            json!({ "code": "line-of-an-fcoe-is-no-data-type", "line": "ℕ → ℕ", "reason": [] }),
        ),
        (
            &with("t : ℕ\nt = fcoe 0 1 (z. ℕ) zero"),
            "ℕ",
            json!({ "code": "fcoe-at-a-data-type-without-indices", "data_type": admitted("ℕ") }),
        ),
        (
            &with("t : ℕ\nt = fcoe 0 1 (z. _) zero"),
            "_",
            json!({ "code": "line-of-an-fcoe-is-open", "undetermined": undetermined(the_blank()) }),
        ),
        (
            &with(
                "t : (P : 𝕀 → Type 0) → Bx (P 0) zero → Bx (P 1) zero\nt P b = fcoe 0 1 (z. Bx (P z) zero) b",
