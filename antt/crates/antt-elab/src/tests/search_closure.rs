// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search` asks congruence closure at its own goal, once, after all its searches (spec §4.13, "The closure"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

/// `E` is the enum of Rattle's plainest contract: `match p { P(y) => y, Q => 0 }` under `requires p ≡ P w ensures r ≡ w`. `Kind` and `code-of` are a table function's: in an arm of
/// `match k { .. }` the need is `zero ≡ code-of k`, and a hypothesis has the arm's equation. `endless` computes for longer than a call may take.
const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data E : Type 0 where
  P : ℕ → E
  Q : E

data Kind : Type 0 where
  A : Kind
  B : Kind
  C : ℕ → Kind

abbrev code-of : Kind → ℕ
code-of A = zero
code-of B = suc zero
code-of (C n) = n

record Arm (k v : Kind) : Type 0 where
  given : k ≡ v

abbrev pick : ℕ → ℕ → ℕ
pick x _ = x

abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev idle : ℕ → ℕ
idle zero = zero
idle (suc n) = idle n

abbrev endless : ℕ
endless = idle (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (suc zero)))))))))))))))))))))))))))

record Known : Type 0 where
  p : E
  y : ℕ
  w : ℕ
  matched : p ≡ P y
  required : p ≡ P w

abbrev T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc _) = ℕ
"#;

/// What became of `it`, which `text` declares.
struct Told {
    status: Status,
    /// of its first error: the kind, what it found, and all its words
    kind: Option<EK>,
    found: String,
    words: String,
    notes: Vec<String>,
}

fn told(text: &str) -> Told {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("`it` has a report");
        let first = d.errors.first();
        Told {
            status: d.status,
            kind: first.map(|e| e.kind.clone()),
            found: first.map(|e| e.message.finding()).unwrap_or_default(),
            words: first.map(|e| e.words().into_owned()).unwrap_or_default(),
            notes: d.notes.iter().map(|(_, m)| m.to_string()).collect(),
        }
    })
}

#[test]
fn what_only_the_closure_proves() {
    for text in [
        // (the two arms: a constructor is injective; two constructors are apart)
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w m r = search",
        "it : (p : E) (w : ℕ) → p ≡ Q → p ≡ P w → zero ≡ w\nit p w m r = search",
        // (by the fields of a hypothesis; by transitivity and congruence alone)
        "it : (c : Known) → c.y ≡ c.w\nit c = search",
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → c ≡ b → f a ≡ f c\nit f a b c p q = search",
        // (by the fields of a listed term and of a listed name that are records, which no hypothesis's field is)
        "it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search (f zero)",
        "axiom known : Known\n\nit : known.y ≡ known.w\nit = search known",
        // (by declared names that are paths as they stand)
        "axiom p : E\naxiom y : ℕ\naxiom w : ℕ\naxiom matched : p ≡ P y\naxiom required : p ≡ P w\n\nit : y ≡ w\nit = search (matched, required)",
        // (A table function's arms. An equation has put a constructor in `k`'s place, and `code-of` computes there: the equation a hypothesis, a field, a field with a bound value, a `let`.)
        "it : (k : Kind) → k ≡ A → zero ≡ code-of k\nit k e = search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = search",
        "it : (k : Kind) (n : ℕ) (c : Arm k (C n)) → n ≡ code-of k\nit k n c = search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = let e = c.given in search",
        // (Past the small shares the goal's sides are computed at their heads. Each throws away parts that would take the whole call, and the two are of unlike shapes, so congruence does not do.)
        "it : (c : Known) → pick c.y endless ≡ pick (pick c.w endless) endless\nit c = search",
    ] {
        let it = told(text);
        assert_eq!(
            (it.status, it.kind),
            (Status::Admitted, None),
            "{text}: {}",
            it.found
        );
    }
}

#[test]
fn what_the_closure_does_not_prove_either() {
    // (the false twin of a table function's arm)
    let it = told("it : (k : Kind) (c : Arm k B) → zero ≡ code-of k\nit k c = search");
    assert_eq!(
        (it.status, it.kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{}",
        it.found
    );
}

#[test]
fn cc_enters_a_function_type() {
    for text in [
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit = cc",
        "it : (y : ℕ) → suc y ≡ zero → ⊥\nit = cc",
        "it : (y w v : ℕ) (f : ℕ → y ≡ w) → w ≡ v → v ≡ y\nit y w v f = cc (f y)",
        "it : (y w : ℕ) → ℕ × (w ≡ y) → y ≡ w\nit y w = cc",
        // (it waits for `x`, as under a λ)
        "wrap : {b c x : ℕ} → (b ≡ x → b ≡ c) → x ≡ c → ℕ\nwrap f p = zero\n\nit : (b c : ℕ) → c ≡ c → ℕ\nit b c p = wrap {b = b} {c = c} (cc) p",
    ] {
        let it = told(text);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.found);
    }
    let it = told("it : (y w v : ℕ) → y ≡ w → y ≡ v\nit = cc");
    assert!(it.found.contains("were taken: `y ≡ w`"), "{}", it.found);
}

/// The closure is asked at the call's own goal alone.
#[test]
fn where_the_closure_is_not_asked() {
    for text in [
        // (a lemma's premise)
        "it : (R : ℕ → Type 0) (by : (y w : ℕ) → y ≡ w → R w) (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → R w\nit R by p y w m r = search by",
        // (a function type that ends in a path: `search` enters it, and the closure is not asked under `search`'s own binders)
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w = search",
        // (a part that is one)
        "it : (p : E) (y w : ℕ) → (y ≡ y) × (p ≡ P y → p ≡ P w → y ≡ w)\nit p y w = search",
    ] {
        let it = told(text);
        assert_eq!(
            (it.status, it.kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{text}"
        );
        let entered = text.ends_with("w = search");
        assert_eq!(it.found.contains("bind them, `λ x. search …`"), entered);
    }
}

#[test]
fn what_the_refusal_says_of_the_closure() {
    // (there are equations, and they leave the sides apart)
    let apart = told("it : (a b c : ℕ) → a ≡ b → a ≡ c\nit a b c p = search").found;
    assert!(
        apart.contains("Congruence closure does not join the two sides: `cc` in place of `search` goes further, and says which equations it took"),
        "{apart}"
    );
    // (a small share has left something out, so `cc` would compute more)
    let cut_short = told(
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → f (pick a endless) ≡ f c\nit f a b c p = search",
    )
    .found;
    assert!(
        cut_short.contains("`cc` in place of `search` goes further, and says what it left out")
            && cut_short.contains("Not every way was tried"),
        "{cut_short}"
    );
    // (the laws of constructors were broken off)
    let deep = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let (l, r) = (deep(500), deep(501));
    let broken_off = told(&format!(
        "it : (k : ℕ) → {l} ≡ {r} → k ≡ zero\nit k e = search"
    ))
    .found;
    assert!(
        broken_off.contains("Not every way was tried"),
        "{broken_off}"
    );
    // (a bound of the walk over the fields leaves something out too)
    let deep = format!("{}ℕ{}", "(ℕ × ".repeat(70), ")".repeat(70));
    let walked = told(&format!("it : (a b : ℕ) → {deep} → T a\nit a b p = search")).found;
    assert!(walked.contains("Not every way was tried"), "{walked}");
    // (they join the sides, and the types bear no proof that is read off: `t` of the equation's line stands at a type that is stuck)
    let ill_typed = told(
        "it : (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))\nit t f m n p = search",
    )
    .found;
    assert!(
        ill_typed.contains("Congruence closure joins the goal's two sides, but no proof that it gives is well typed"),
        "{ill_typed}"
