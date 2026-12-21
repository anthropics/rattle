// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lemma about a bundle, `… → Q R 𝓡 (𝓡.op a b)`, at a goal whose bundle is a constant, end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

const PRE: &str = r#"record Ops (R : Type 0) : Type 0 where
  op : R → R → R

data Q (R : Type 0) (𝓡 : Ops R) (a : R) : Type 0 where
  mk : Q R 𝓡 a

qa : {R : Type 0} {𝓡 : Ops R} {a b : R} → Q R 𝓡 a → Q R 𝓡 b → Q R 𝓡 (𝓡.op a b)
qa p q = mk

data D : Type 0 where
  d e : D

data F (C : Type 0) : Type 0 where
  d1 e1 : F C

dop : D → D → D
dop d y = d
dop e y = y

fop : {C : Type 0} → F C → F C → F C
fop d1 y = d1
fop e1 y = y

D·ops : Ops D
D·ops = record { op = dop }

F·ops : {C : Type 0} → Ops (F C)
F·ops = record { op = fop }

abbrev D·lit : Ops D
D·lit = record { op = dop }

abbrev F·lit : {C : Type 0} → Ops (F C)
F·lit = record { op = fop }

abbrev plus : D → D → D
plus x y = D·ops.op x y

record Big (R : Type 0) : Type 0 where
  op : R → R → R
  e : R

abbrev small : {R : Type 0} → Big R → Ops R
small b = record { op = b.op }

Big·D : Big D
Big·D = record { op = dop; e = d }

abbrev plus2 : {C : Type 0} → F C → F C → F C
plus2 x y = F·ops.op x y
"#;

/// The status of `it`, which `text` declares, and the kind of its first error.
fn verdict(text: &str) -> (Status, Option<EK>) {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (d.status, d.errors.first().map(|e| e.kind.clone()))
    })
}

/// `D·ops.op x y` is stuck on a constant that does not unfold here, as `b.op x y` is on a variable: the lemma's `𝓡.op a b` fits both.
#[test]
fn a_bundle_that_is_a_sealed_constant() {
    for text in [
        // (a variable, as it always was)
        "it : (R : Type 0) (b : Ops R) (x y : R) → Q R b x → Q R b y → Q R b (b.op x y)\nit R b x y p q = search qa",
        "it : (x y : D) → Q D D·ops x → Q D D·ops y → Q D D·ops (D·ops.op x y)\nit x y p q = search qa",
        // (a constant that takes an argument; and each behind an abbreviation)
        "it : {C : Type 0} (x y : F C) → Q (F C) F·ops x → Q (F C) F·ops y → Q (F C) F·ops (F·ops.op x y)\nit x y p q = search qa",
        "it : (x y : D) → Q D D·ops x → Q D D·ops y → Q D D·ops (plus x y)\nit x y p q = search qa",
        "it : {C : Type 0} (x y : F C) → Q (F C) F·ops x → Q (F C) F·ops y → Q (F C) F·ops (plus2 x y)\nit x y p q = search qa",
        // (a parent bundle made from a sealed one: the goal shows it for `𝓡`, and the conversion confirms that its `.op` is the sealed one's)
        "it : (x y : D) → Q D (small Big·D) x → Q D (small Big·D) y → Q D (small Big·D) (Big·D.op x y)\nit x y p q = search qa",
    ] {
        assert_eq!(verdict(text), (Status::Admitted, None), "{text}");
    }
}

/// A bundle that unfolds to a record value: `D·lit.op x y` has computed to `dop x y`, and the projection is gone. The goal shows the bundle as another argument: it is held to its
/// type and put into the lemma's conclusion, which is read once more.
#[test]
fn a_bundle_that_unfolds_and_that_the_goal_shows() {
    for text in [
        "it : (x y : D) → Q D D·lit x → Q D D·lit y → Q D D·lit (dop x y)\nit x y p q = search qa",
        "it : {C : Type 0} (x y : F C) → Q (F C) F·lit x → Q (F C) F·lit y → Q (F C) F·lit (fop x y)\nit x y p q = search qa",
    ] {
        assert_eq!(verdict(text), (Status::Admitted, None), "{text}");
    }
}

/// A lemma with a level parameter of its own: the level that the failed reading has noted is settled with the rest.
#[test]
fn a_bundle_that_unfolds_and_a_lemma_at_any_level() {
    let more = "record Ol {ℓ} (R : Type ℓ) : Type ℓ where\n  op : R → R → R\n\n\
                data Tl {ℓ} (R : Type ℓ) (𝓡 : Ol R) (a : R) : Type ℓ where\n  tk : Tl R 𝓡 a\n\n\
                tl {ℓ} : {R : Type ℓ} {𝓡 : Ol R} {a b : R} → Tl R 𝓡 a → Tl R 𝓡 b → Tl R 𝓡 (𝓡.op a b)\ntl p q = tk\n\n\
                abbrev Ol·lit : Ol D\nOl·lit = record { op = dop }\n";
    assert_eq!(
        verdict(&format!(
            "{more}\nit : (x y : D) → Tl D Ol·lit x → Tl D Ol·lit y → Tl D Ol·lit (dop x y)\nit x y p q = search tl"
        )),
        (Status::Admitted, None)
    );
    // (a field that computes to a type former, whose parts only the second reading finds)
    for former in ["×", "→"] {
        let text = format!(
            "{more}\nabbrev Ty : Ol (Type 0)\nTy = record {{ op = λ A B. A {former} B }}\n
it : (A B : Type 0) → Tl (Type 0) Ty A → Tl (Type 0) Ty B → Tl (Type 0) Ty (A {former} B)\nit A B p q = search tl"
        );
        assert_eq!(verdict(&text), (Status::Admitted, None), "{former}");
