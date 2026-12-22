

















                        "{family} ({r} ⇝ {r2}), re-admission: [{}] in {:?}: {}\n--- file ---\n{src}\n--- then ---\n{again}",
                        "{family} ({r} ⇝ {r2}): [{}] in {:?}: {}\n--- file ---\n{src}",
                        e.definition,
                        e.definition,
                        e.kind.name(),
                        e.kind.name(),
                        e.message
                        e.message
                    "gNf : {binders} → {ty}\ngNf = {nf}\n\ngSame : {binders} → Path ({ty}) (g {args}) (gNf {args})\ngSame = {lam} ⟨_⟩ g {args}\n"
                    "pair (coe {r} {r2} (z. F z) a) (coe {r} {r2} (z. Path (F z) (coe {r} z (z'. F z') a) (coe {r} z (z'. F z') a)) (⟨_⟩ a))"
                    ("F m n a j k", "λ F (m n : 𝕀) a (j k : 𝕀).")
                    ("F m n x y j k", "λ F (m n : 𝕀) x y (j k : 𝕀).")
                    )),
                    ));
                    .expect("g was admitted");
                    .normal_form("g", core_text::BY)
                    binders,
                    continue;
                    continue;
                    Err(e) => failures.push(format!(
                    failures.push(format!(
                    family,
                    Ok(_) => readmitted += 1,
                    src,
                    ty,
                "coe {r} {r2} (z. PO F z) (push (F {r}) (F {r} → F {r}) (F {r}) (λ c. c) (λ c d. c) a j)"
                "coe {r} {r2} (z. Trunc (F z)) (hcom 0 k (Trunc (F {r})) [j = 0 ↦ w. x | j = 1 ↦ w. squash (F {r}) x y w] x)"
                )
                );
                // the printed normal form, written back at its type and proved equal to g
                format!(
                format!("coe {r} {r2} (z. Cyl (F z)) (inl a)")
                format!("coe {r} {r2} (z. Cyl (F z)) (inr a)")
                format!("coe {r} {r2} (z. Cyl (F z)) (seg (F {r}) a k)")
                format!("coe {r} {r2} (z. Cyl (F z)) (seg (F {r}) a k)")
                format!("coe {r} {r2} (z. Susp (F z)) north")
                format!("coe {r} {r2} (z. Susp (F z)) south")
                format!("coe {r} {r2} (z. Tri (F z)) (half (F {r}) a 0)")
                format!("coe {r} {r2} (z. Tri (F z)) (tln (F {r}) a j)")
                format!("coe {r} {r2} (z. Tri (F z)) (tln (F {r}) a k)")
                format!("coe {r} {r2} (z. Trunc (F z)) (squash (F {r}) x y k)")
                format!("inl (coe {r} {r2} (z. F z) a)")
                format!("pinr (coe {r} {r2} (z. F z → F z) (λ d. a))")
                format!("tpt (coe {r} {r2} (z. F z) a)")
                if let Err(e) = session.load(&src) {
                if tried % 5 != 0 {
                let (args, lam) = if fam.point_binder {
                let again = format!(
                let Generated {
                let mut session = core_text::session(antt_terms::StackBudget::UNLIMITED);
                let nf = session
                match session.load(&again) {
                tried += 1;
                }
                }
                }
                } = render(fam, r, r2);
                } else {
                };
            "cohDiag : {binders} → Sub ({ty}) [{r} = {r2} ↦ {inner}]\ncohDiag = {lam} let v : {ty} = g {args} in in_s v\n"
            "coh{k} : {binders} → Sub ({ty}) [{phi} ↦ {w}]\ncoh{k} = {lam} let v : {ty} = g {args} in in_s v\n\n",
            "F m n a j k",
            "F m n x y j k",
            "{} of {tried} configurations failed; first:\n{}",
            "λ F (m n : 𝕀) a (j k : 𝕀).",
            "λ F (m n : 𝕀) x y (j k : 𝕀).",
            ("(j = 0) ∧ (k = 0)", |r, r2| {
            ("(j = 1) ∧ (k = 0)", |r, r2| {
            ("j = 0", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) x")),
            ("j = 0", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) x")),
            ("j = 0", |r, r2| format!("pinl (coe {r} {r2} (z. F z) a)")),
            ("j = 0", |r, r2| {
            ("j = 0", |r, r2| {
            ("j = 0", |r, r2| {
            ("j = 0", |r, r2| {
            ("j = 0", |r, r2| {
            ("j = 1", |_, _| "dpt".to_string()),
            ("j = 1", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) y")),
            ("j = 1", |r, r2| format!("tpt (coe {r} {r2} (z. F z) a)")),
            ("j = 1", |r, r2| {
            ("j = 1", |r, r2| {
            ("j = 1", |r, r2| {
            ("j = 1", |r, r2| {
            ("j = k", |r, r2| format!("tpt (coe {r} {r2} (z. F z) a)")),
            ("k = 0", |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) x")),
            ("k = 0", |r, r2| {
            ("k = 1", |r, r2| {
            ("k = 1", |r, r2| {
            )
            )
            failures.is_empty(),
            failures.len(),
            failures[0]
            for (r, r2) in ENDS {
            format!(
            format!(
            format!("(a : F {r}) (j k : 𝕀)"),
            format!("(x y : Trunc (F {r})) (j k : 𝕀)"),
            format!("coe {r} {r2} (z. DP F z) (dpath (F {r}) (λ u. Path (F {r}) u u) a (⟨_⟩ a) j)")
            w = want(r, r2)
            }
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
        (
        (
        )
        )
        );
        );
        );
        // a composite to a VARIABLE target k, so that its coerced cap is exposed under k = 0
        // congruence: the parameter function applied at the SOURCE, then coerced (here the
        // functions are λc.c and λc d.c)
        // the second field coerced along its type at the first field's FILLER
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(
        assert!(readmitted > 0, "no normal form was re-admitted");
        binders,
        body: |r, r2| format!("coe {r} {r2} (z. Cyl (F z)) (sq (F {r}) a j k)"),
        body: |r, r2| format!("coe {r} {r2} (z. Susp (F z)) (merid (F {r}) a j)"),
        body: |r, r2| format!("coe {r} {r2} (z. Tri (F z)) (half (F {r}) a j)"),
        body: |r, r2| format!("coe {r} {r2} (z. Tri (F z)) (tri (F {r}) a j k)"),
        body: |r, r2| format!("coe {r} {r2} (z. Trunc (F z)) (squash (F {r}) x y j)"),
        body: |r, r2| {
        body: |r, r2| {
        body: |r, r2| {
        eprintln!("{tried} configurations, {readmitted} normal forms re-admitted");
        faces: &[
        faces: &[
        faces: &[
        faces: &[
        faces: &[
        faces: &[
        faces: &[
        faces: &[
        family: fam.name,
        for fam in FAMILIES {
        let close = rest.find(") (").expect("body shape");
        let inner = &rest[close + 3..rest.len() - 1];
        let mut failures: Vec<String> = Vec::new();
        let mut readmitted = 0;
        let mut tried = 0;
        let prefix = format!("coe {r} {r2} (z. ");
        let rest = body.strip_prefix(&prefix).expect("body shape");
        name: "composite at the truncation",
        name: "cylinder square",
        name: "dependent telescope",
        name: "half line (one-sided)",
        name: "pushout with moving parameters",
        name: "suspension",
        name: "triangle (diagonal face)",
        name: "truncation",
        point_binder: false,
        point_binder: false,
        point_binder: true,
        point_binder: true,
        point_binder: true,
        point_binder: true,
        point_binder: true,
        point_binder: true,
        src += &format!(
        src += &format!(
        src,
        ty,
        ty: |r2| format!("Cyl (F {r2})"),
        ty: |r2| format!("DP F {r2}"),
        ty: |r2| format!("PO F {r2}"),
        ty: |r2| format!("Susp (F {r2})"),
        ty: |r2| format!("Tri (F {r2})"),
        ty: |r2| format!("Tri (F {r2})"),
        ty: |r2| format!("Trunc (F {r2})"),
        ty: |r2| format!("Trunc (F {r2})"),
        }
        },
        },
        },
    ("0", "0"),
    ("0", "1"),
    ("0", "m"),
    ("1", "0"),
    ("1", "m"),
    ("1", "n"),
    ("m", "0"),
    ("m", "1"),
    ("m", "m"),
    ("m", "n"),
    ("n", "1"),
    ("n", "m"),
    // a DIAGONAL face j = k (tube clause j = k) beside an endpoint face carrying an earlier path
    // a ONE-SIDED boundary: a tube on j = 1 only; at the free end j = 0 nothing is demanded
    // beyond coherence (the sweep's restriction machinery checks evaluate-then-restrict there too)
    // constructor and a second endpoint face meeting the diagonal at the corner
    // the diagonal: under r = r' (satisfiable unless they are the two endpoints) coe is the identity
    antt_terms::with_large_stack(|_| {
    binders: String,
    body: fn(&str, &str) -> String,
    faces: &'static [Expected],
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    family: &'static str,
    for (k, (phi, want)) in fam.faces.iter().enumerate() {
    Generated {
    if !(endpoint(r) && endpoint(r2) && r != r2) {
    let (own, args, lam) = if fam.point_binder {
    let binders = format!("(F : 𝕀 → Type 0) (m n : 𝕀) {own}");
    let body = (fam.body)(r, r2);
    let endpoint = |d: &str| d == "0" || d == "1";
    let mut src = format!("{PRELUDE}g : {binders} → {ty}\ng = {lam} {body}\n\n");
    let ty = (fam.ty)(r2);
    name: &'static str,
    point_binder: bool,
    src: String,
    ty: fn(&str) -> String,
    ty: String,
    }
    }
    }
    } else {
    });
    },
    },
    },
    },
    },
    },
    },
    },
    };
  dpath : (a : A) → (b : B a) → (i : 𝕀) → DPair A B [i = 0 ↦ pair a b | i = 1 ↦ dpt]
  dpt   : DPair A B
  half : (a : A) → (j : 𝕀) → Tri A [j = 1 ↦ tpt a]
  inc    : A → Trunc A
  inl : A → Cyl A
  inr : A → Cyl A
  merid : (a : A) → (i : 𝕀) → Susp A [i = 0 ↦ north | i = 1 ↦ south]
  north : Susp A
  pair  : (a : A) → (b : B a) → DPair A B
  pinl : A → Pushout A B C f g
  pinr : B → Pushout A B C f g
  push : (c : C) → (i : 𝕀) → Pushout A B C f g [i = 0 ↦ pinl (f c) | i = 1 ↦ pinr (g c)]
  seg : (a : A) → (j : 𝕀) → Cyl A [j = 0 ↦ inl a | j = 1 ↦ inr a]
  south : Susp A
  sq  : (a : A) → (i j : 𝕀) → Cyl A [i = 0 ↦ seg A a j | i = 1 ↦ seg A a j | j = 0 ↦ inl a | j = 1 ↦ inr a]
  squash : (x : Trunc A) → (y : Trunc A) → (i : 𝕀) → Trunc A [i = 0 ↦ x | i = 1 ↦ y]
  tln  : (a : A) → (j : 𝕀) → Tri A [j = 0 ↦ tpt a | j = 1 ↦ tpt a]
  tpt  : A → Tri A
  tri  : (a : A) → (j k : 𝕀) → Tri A [j = 0 ↦ tln A a k | j = k ↦ tpt a | k = 1 ↦ tln A a j]
";
#[path = "common/core_text.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a Σ-like type over a dependent two-field telescope, a triangle with a DIAGONAL face and a
//! along a line of instances, or a composite at the truncation coerced likewise — the generic
//! argument's term under the face), is put in the Sub type whose faces are what congruence demands
//! at every pair of ends; for the composite at the truncation it is not known. At the pushout the
//! constructor corrected by a backward fhcom; docs/kernel/kan-data.md "Coercion"), through the
//! constructor of the suspension, the propositional truncation, a two-dimensional cylinder, a
//! cylinder square one of the family's Sub types refuses the uncorrected rebuild at every pair
//! equal to the original. Small (96 configurations: 8 families at 12 pairs of ends): no sampling.
//! explicitly coerced point constructor); on the diagonal r = r', the argument itself. Not every
//! faces when restricted AFTER it is built (Cavallo–Harper, CHTT Part IV Fig. 8: the rebuilt
//! family can tell Cavallo–Harper's correction from the uncorrected rebuild (the constructor over
//! fixture pair fixtures/accept/hits/CoePushoutCongruence.core.antt and
//! fixtures/reject/hits/CoePushoutUncorrected.core.antt, whose functions are variables, does
//! its coerced fields, with no backward fhcom). For the triangle, the one-sided line and the
//! of ends but the two diagonal ones (m ⇝ m and 0 ⇝ 0). Those of the suspension, the truncation,
//! one-sided line (docs/kernel/hits.md: any set of faces), at generic dimensions, coerced r ⇝ r'
//! Property test: coe along a line in the parameters of a higher inductive type agrees with its
//! pushout all five of whose parameters move along the line (faces apply a parameter FUNCTION),
//! result, bound by a `let` so that it is built before any face is assumed (in_s evaluates its own
//! tell the two apart. Some results' normal forms are written back at their type and proved
//! text front door, in the manner of universe_coherence.rs. For each configuration — a higher
//! the pushout with the functions used here (λ c. c and λ c d. c) and the Σ-like type accept it
//! there: under a face of the constructor, coe of that face (for the pushout and the Σ-like type written out as the
/// "(x y : Trunc (F r)) (j k : 𝕀)", the result type at r', the coerced TERM at the generic
/// (as a function of r, r').
/// (r, r'): endpoints, an endpoint and a free dimension m or n, two free dimensions, diagonals.
/// A face of the coerced constructor: its cofibration and the term congruence demands there
/// dimensions j, k, and its faces.
/// One family: whether the binders after F, m, n are "(a : F r) (j k : 𝕀)" or
];
];
const ENDS: [(&str, &str); 12] = [
const FAMILIES: &[Family] = &[
const PRELUDE: &str = "\
data Cyl (A : Type 0) : Type 0 where
data DPair (A : Type 0) (B : A → Type 0) : Type 0 where
data Pushout (A : Type 0) (B : Type 0) (C : Type 0) (f : C → A) (g : C → B) : Type 0 where
data Susp (A : Type 0) : Type 0 where
data Tri (A : Type 0) : Type 0 where
data Trunc (A : Type 0) : Type 0 where
DP : (F : 𝕀 → Type 0) → 𝕀 → Type 0
DP = λ F (z : 𝕀). DPair (F z) (λ u. Path (F z) u u)
fn coe_at_higher_sorts_agrees_with_its_faces() {
fn render(fam: &Family, r: &'static str, r2: &'static str) -> Generated {
mod core_text;
PO : (F : 𝕀 → Type 0) → 𝕀 → Type 0
PO = λ F (z : 𝕀). Pushout (F z) (F z → F z) (F z) (λ c. c) (λ c d. c)
struct Family {
struct Generated {
type Expected = (&'static str, fn(&str, &str) -> String);
}
}
}
}
