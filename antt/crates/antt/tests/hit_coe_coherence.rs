// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Property test: coe along a line in the parameters of a higher inductive type agrees with its
//! faces when restricted AFTER it is built (Cavallo–Harper, CHTT Part IV Fig. 8: the rebuilt
//! constructor corrected by a backward fhcom; docs/kernel/kan-data.md "Coercion"), through the
//! text front door, in the manner of universe_coherence.rs. For each configuration — a higher
//! constructor of the suspension, the propositional truncation, a two-dimensional cylinder, a
//! pushout all five of whose parameters move along the line (faces apply a parameter FUNCTION),
//! a Σ-like type over a dependent two-field telescope, a triangle with a DIAGONAL face and a
//! one-sided line (docs/kernel/hits.md: any set of faces), at generic dimensions, coerced r ⇝ r'
//! along a line of instances, or a composite at the truncation coerced likewise — the generic
//! result, bound by a `let` so that it is built before any face is assumed (in_s evaluates its own
//! argument's term under the face), is put in the Sub type whose faces are what congruence demands
//! there: under a face of the constructor, coe of that face (for the pushout and the Σ-like type written out as the
//! explicitly coerced point constructor); on the diagonal r = r', the argument itself. Not every
//! family can tell Cavallo–Harper's correction from the uncorrected rebuild (the constructor over
//! its coerced fields, with no backward fhcom). For the triangle, the one-sided line and the
//! cylinder square one of the family's Sub types refuses the uncorrected rebuild at every pair
//! of ends but the two diagonal ones (m ⇝ m and 0 ⇝ 0). Those of the suspension, the truncation,
//! the pushout with the functions used here (λ c. c and λ c d. c) and the Σ-like type accept it
//! at every pair of ends; for the composite at the truncation it is not known. At the pushout the
//! fixture pair fixtures/accept/hits/CoePushoutCongruence.core.antt and
//! fixtures/reject/hits/CoePushoutUncorrected.core.antt, whose functions are variables, does
//! tell the two apart. Some results' normal forms are written back at their type and proved
//! equal to the original. Small (96 configurations: 8 families at 12 pairs of ends): no sampling.

#[path = "common/core_text.rs"]
mod core_text;

const PRELUDE: &str = "\
data Susp (A : Type 0) : Type 0 where
  north : Susp A
  south : Susp A
  merid : (a : A) → (i : 𝕀) → Susp A [i = 0 ↦ north | i = 1 ↦ south]

data Trunc (A : Type 0) : Type 0 where
  inc    : A → Trunc A
  squash : (x : Trunc A) → (y : Trunc A) → (i : 𝕀) → Trunc A [i = 0 ↦ x | i = 1 ↦ y]

data Cyl (A : Type 0) : Type 0 where
  inl : A → Cyl A
  inr : A → Cyl A
  seg : (a : A) → (j : 𝕀) → Cyl A [j = 0 ↦ inl a | j = 1 ↦ inr a]
  sq  : (a : A) → (i j : 𝕀) → Cyl A [i = 0 ↦ seg A a j | i = 1 ↦ seg A a j | j = 0 ↦ inl a | j = 1 ↦ inr a]

data Pushout (A : Type 0) (B : Type 0) (C : Type 0) (f : C → A) (g : C → B) : Type 0 where
  pinl : A → Pushout A B C f g
  pinr : B → Pushout A B C f g
  push : (c : C) → (i : 𝕀) → Pushout A B C f g [i = 0 ↦ pinl (f c) | i = 1 ↦ pinr (g c)]

data DPair (A : Type 0) (B : A → Type 0) : Type 0 where
  pair  : (a : A) → (b : B a) → DPair A B
  dpt   : DPair A B
  dpath : (a : A) → (b : B a) → (i : 𝕀) → DPair A B [i = 0 ↦ pair a b | i = 1 ↦ dpt]

PO : (F : 𝕀 → Type 0) → 𝕀 → Type 0
PO = λ F (z : 𝕀). Pushout (F z) (F z → F z) (F z) (λ c. c) (λ c d. c)

DP : (F : 𝕀 → Type 0) → 𝕀 → Type 0
DP = λ F (z : 𝕀). DPair (F z) (λ u. Path (F z) u u)

data Tri (A : Type 0) : Type 0 where
  tpt  : A → Tri A
  tln  : (a : A) → (j : 𝕀) → Tri A [j = 0 ↦ tpt a | j = 1 ↦ tpt a]
  tri  : (a : A) → (j k : 𝕀) → Tri A [j = 0 ↦ tln A a k | j = k ↦ tpt a | k = 1 ↦ tln A a j]
  half : (a : A) → (j : 𝕀) → Tri A [j = 1 ↦ tpt a]

";

/// (r, r'): endpoints, an endpoint and a free dimension m or n, two free dimensions, diagonals.
const ENDS: [(&str, &str); 12] = [
    ("0", "1"),
    ("1", "0"),
    ("0", "m"),
    ("m", "0"),
    ("1", "n"),
    ("n", "1"),
    ("m", "n"),
    ("n", "m"),
    ("m", "m"),
    ("0", "0"),
    ("m", "1"),
    ("1", "m"),
];

struct Generated {
    family: &'static str,
    src: String,
    binders: String,
    ty: String,
}

/// A face of the coerced constructor: its cofibration and the term congruence demands there
/// (as a function of r, r').
type Expected = (&'static str, fn(&str, &str) -> String);

/// One family: whether the binders after F, m, n are "(a : F r) (j k : 𝕀)" or
/// "(x y : Trunc (F r)) (j k : 𝕀)", the result type at r', the coerced TERM at the generic
/// dimensions j, k, and its faces.
struct Family {
    name: &'static str,
    point_binder: bool,
    ty: fn(&str) -> String,
    body: fn(&str, &str) -> String,
    faces: &'static [Expected],
}

const FAMILIES: &[Family] = &[
    // a DIAGONAL face j = k (tube clause j = k) beside an endpoint face carrying an earlier path
    // constructor and a second endpoint face meeting the diagonal at the corner
    Family {
        name: "triangle (diagonal face)",
        point_binder: true,
        ty: |r2| format!("Tri (F {r2})"),
        body: |r, r2| format!("coe {r} {r2} (z. Tri (F z)) (tri (F {r}) a j k)"),
        faces: &[
            ("j = k", |r, r2| format!("tpt (coe {r} {r2} (z. F z) a)")),
            ("j = 0", |r, r2| {
                format!("coe {r} {r2} (z. Tri (F z)) (tln (F {r}) a k)")
            }),
            ("k = 1", |r, r2| {
                format!("coe {r} {r2} (z. Tri (F z)) (tln (F {r}) a j)")
            }),
            ("(j = 0) ∧ (k = 0)", |r, r2| {
                format!("tpt (coe {r} {r2} (z. F z) a)")
            }),
        ],
    },
    // a ONE-SIDED boundary: a tube on j = 1 only; at the free end j = 0 nothing is demanded
    // beyond coherence (the sweep's restriction machinery checks evaluate-then-restrict there too)
    Family {
        name: "half line (one-sided)",
        point_binder: true,
        ty: |r2| format!("Tri (F {r2})"),
        body: |r, r2| format!("coe {r} {r2} (z. Tri (F z)) (half (F {r}) a j)"),
        faces: &[
            ("j = 1", |r, r2| format!("tpt (coe {r} {r2} (z. F z) a)")),
            ("j = 0", |r, r2| {
                format!("coe {r} {r2} (z. Tri (F z)) (half (F {r}) a 0)")
            }),
        ],
    },
    Family {
        name: "suspension",
        point_binder: true,
        ty: |r2| format!("Susp (F {r2})"),
        body: |r, r2| format!("coe {r} {r2} (z. Susp (F z)) (merid (F {r}) a j)"),
        faces: &[
            ("j = 0", |r, r2| {
                format!("coe {r} {r2} (z. Susp (F z)) north")
            }),
            ("j = 1", |r, r2| {
                format!("coe {r} {r2} (z. Susp (F z)) south")
            }),
        ],
    },
    Family {
        name: "truncation",
        point_binder: false,
        ty: |r2| format!("Trunc (F {r2})"),
        body: |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) (squash (F {r}) x y j)"),
        faces: &[
            ("j = 0", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) x")),
            ("j = 1", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) y")),
        ],
    },
    Family {
        // a composite to a VARIABLE target k, so that its coerced cap is exposed under k = 0
        name: "composite at the truncation",
        point_binder: false,
        ty: |r2| format!("Trunc (F {r2})"),
        body: |r, r2| {
            format!(
                "coe {r} {r2} (z. Trunc (F z)) (hcom 0 k (Trunc (F {r})) [j = 0 ↦ w. x | j = 1 ↦ w. squash (F {r}) x y w] x)"
