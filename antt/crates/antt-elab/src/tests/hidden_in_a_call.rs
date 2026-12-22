


















                "{text}{said}"
                "{}p Q m a b e1 e2 t = unfold pick in rw e1 (rw e2 t)\n",
                "{}unfolding pick\np Q m a b e1 e2 t = rw e1 (rw e2 t)\n",
                said.contains(&format!("put `{name}` in the list as well")),
                sig("pick a m")
                sig("pick a m")
            "choose",
            "p : (n m : ℕ) → half n ≡ zero → choose (λ x. x) n m ≡ pred m\nunfolding choose\np n m e = ",
            "p : (n m : ℕ) → half n ≡ zero → n ⊕ m ≡ pred m\nunfolding ◌⊕◌\np n m e = ",
            "{said}"
            "{said}"
            "{text}{said}"
            "◌⊕◌",
            ),
            ),
            ),
            check_with(&src, "t", &mut none, CheckOptions::on(stack))
            format!(
            format!(
            format!("{}p Q m a b e1 e2 t = rw e1 (rw e2 t)\n", sig("wf a m")),
            let mut none = MemoryModules(Default::default());
            None => assert!(!said.contains("inside a call of"), "{text}{said}"),
            None,
            said.contains("no occurrence of the path's left endpoint"),
            said.contains("no occurrence of the path's left endpoint"),
            said.contains(&format!("put `{name}` in the list as well")),
            Some("pick"),
            Some("pick"),
            Some(name) => assert!(
        "mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\nmutual\n  ve : E → ℕ → ℕ\n  ve ez m = half m\n  ve (es o) m = vo o m\n\n  vo : O → ℕ → ℕ\n  vo (os e) m = ve e m\n\np : (x : E) (m : ℕ) → half m ≡ zero → ve x m ≡ suc (suc (suc (suc (suc (suc zero)))))\nunfolding ve\np x m e = rw e\n",
        "p : (n m : ℕ) → half m ≡ zero → pick n n ≡ zero\nunfolding pick\np n m e = rw e\n",
        "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\np n m e = rw e\n",
        "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\nunfolding pick\np n pick e = rw e\n",
        "p : (P : ℕ → Type 0) (n m a b : ℕ) → a ≡ b → half n ≡ zero → P b → P (sel n a m)\nunfolding sel\np P n m a b e1 e2 t = rw (e1, e2) t\n",
        "p : (Q : zero ≡ zero → Type 0) (r : (k : ℕ) → zero ≡ zero) (n m : ℕ) → half n ≡ zero → Q (λ i. zero) → Q (lem r n m)\nunfolding lem\np Q r n m e q = rw e q\n",
        "p : (Q : ℕ → ℕ → Type 0) (n m : ℕ) → half n ≡ zero → Q m (pred m) → Q m (pick n m)\nunfolding pick\np Q n pick e q = rw e q\n",
        "{said}"
        "{}",
        (
        (
        (
        (
        (
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (`pick` does not unfold here)
        // (a member of a `mutual` block is kept under a name of antt's own, whose last segment the goal may show as a number)
        // (a variable hides the name)
        // (and the goal shows the variable beside the definition)
        // (its type ends in a path: as an entry it would be an equation)
        // (the endpoint is nowhere)
        // (the second equation of a list: what the list opens is opened for the first too)
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(!said.contains("inside a call of"), "{said}");
        assert_eq!(decl(&c, "p").status, Status::Rejected);
        assert_eq!(decl(&c, "p").status, Status::Rejected, "{text}");
        assert_eq!(p.status, Status::Admitted, "{}", refusal(p));
        decl(&c, "p").status,
        format!("p : (Q : ℕ → Type 0) → (m a b : ℕ) → a ≡ b → half b ≡ zero → Q zero → Q ({of})\n")
        let c = check(&format!("{sig}rw (e, {name})\n"));
        let c = check(text);
        let c = in_a_module(text.clone());
        let p = decl(&c, "p");
        let said = refusal(decl(&c, "p"));
        let said = refusal(decl(&c, "p"));
        let said = refusal(decl(&check(&format!("{sig}rw e\n")), "p"));
        let src = format!("{PRE}{more}{text}");
        match named {
        refusal(decl(&c, "p"))
        said.contains("no occurrence of the path's left endpoint"),
        Status::Admitted,
        }
        })
    (c.decls.iter().find(|d| d.name == name))
    );
    );
    // an operator, and a definition with a level parameter: named as they are written, and so admitted
    // what it says to write is admitted
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
    assert!(
    assert!(said.contains(NAMES_IT), "{said}");
    assert_eq!(
    assert_eq!(decl(&c, "p").status, Status::Rejected);
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
    for (sig, name) in [
    for (text, named) in [
    for text in [
    let c = check(&format!("{sig}p n m e = rw (e, pick)\n"));
    let c = check(&format!("{sig}p n m e = rw e\n"));
    let in_a_module = |text: String| {
    let more = "abbrev wf : ℕ → ℕ → ℕ\nwf n m = go m\n  where\n    go : ℕ → ℕ\n    go zero = half n\n    go (suc k) = k\n\n";
    let said = refusal(decl(&c, "p"));
    let sig = "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\nunfolding pick\n";
    let sig = |of: &str| {
    let src = format!("{PRE}{text}");
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
    }
    }
    }
    };
    };
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `rw` finds no occurrence of an endpoint that the goal holds only in the clauses of a call which is stuck. The refusal names the definition
//! to put into the list, and with it there the rewrite goes through.
/// A rewrite leaves open what it has opened, and the goal that it leaves is printed under antt's own names: `‹where-bound … wf.@where.go›`. An
/// inner `rw` names none of those, which no text can write. (In a module of a library, where a kernel name has the module's before
/// it; a plain definition is still named there.)
/// Nothing is named where to open the call would not show the endpoint, or where an entry of the list could not open it.
abbrev pred : ℕ → ℕ
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
choose f n (suc k) = f k
choose f n zero = f (half n)
choose {ℓ} : {A : Type ℓ} → (ℕ → A) → ℕ → ℕ → A
const NAMES_IT: &str = "The endpoint stands inside a call of `pick`, which the search left shut: put `pick` in the list as well, and that call is opened.";
const PRE: &str = "\
data ℕ : Type 0 where
fn a_name_that_antt_has_made_is_not_named() {
fn check(text: &str) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn no_call_is_named_that_would_not_serve() {
fn refusal(d: &DeclReport) -> String {
fn the_refusal_names_the_call_that_hides_the_endpoint() {
half (suc (suc n)) = suc (half n)
half (suc zero) = zero
half : ℕ → ℕ
half zero = zero
infix 4 ◌≡◌
infixl 6 ◌⊕◌
lem : (q : (k : ℕ) → zero ≡ zero) (n m : ℕ) → zero ≡ zero
lem q n (suc k) = q k
lem q n zero = q (half n)
n ⊕ suc k = k
n ⊕ zero = half n
pick : ℕ → ℕ → ℕ
pick n (suc k) = k
pick n zero = half n
pred (suc k) = k
pred zero = zero
sel : ℕ → ℕ → ℕ → ℕ
sel n x (suc k) = x
sel n x zero = half n
use crate::session::{
}
}
}
}
}
}
};
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
◌⊕◌ : ℕ → ℕ → ℕ
