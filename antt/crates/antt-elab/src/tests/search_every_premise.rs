









                axiom rk : (i n : ℕ) → i ≤ n → Small n → Pk n → Fits i\n\naxiom Ln : ℕ → ℕ → Type 0\naxiom ls : (a b : ℕ) → Ln a b → Small b\n\n\
                record Two (i : ℕ) : Type 0 where\n  one : Fits i\n  two : Fits zero\n\n";
            "it : (i n m : ℕ) → i ≤ n → n ≤ m → Small m → Fits i\nit i n m p q r = search (scaled, ≤-trans)"
            "it : (i n m : ℕ) → i ≤ n → Small m → Fits i\nit i n m p r = search (scaled, ≤-trans)"
            "{more}it : (i n m : ℕ) → i ≤ n → n ≤ m → Small m → A1 m → D1 m → Fits i\nit i n m p q s a d = search (rk, ≤-trans)"
            (d.status, notes, said.unwrap_or_default())
            d.errors.first().map(|e| e.kind.clone()),
            d.status,
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            let notes: Vec<String> = d.notes.iter().map(|(_, m)| m.clone()).collect();
            let said = d.errors.first().map(|e| e.message.finding());
            super::search::passes_told(d, "every-premise"),
        !notes.iter().any(|m| m.contains("made no use of")),
        "it : (i n m : ℕ) → i ≤ n → n ≤ m → Small m → Two i\nit i n m p q r = search (scaled, ≤-trans)".to_string(),
        "it : (i n m k : ℕ) → i ≤ n → n ≤ m → (ℕ → Ln k m) → Fits i\nit i n m k p q l = search (scaled, ≤-trans, ls, l zero)".to_string(),
        "{notes:?}"
        "{said}"
        (
        (0, Status::Admitted, None)
        (0, Status::Admitted, None)
        (0, Status::Admitted, None)
        (0, Status::Rejected, Some(EK::NoProofFound))
        (1, Status::Rejected, Some(EK::NoProofFound))
        )
        )),
        ),
        ),
        antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let src = format!("{PRE}\n{more}{text}\n");
        said.contains("no proof was found of `.two`") && !said.contains("`.one`"),
        settled(
        settled(
        settled("it : (i n : ℕ) → i ≤ n → Small n → Fits i\nit i n p r = search (scaled, ≤-trans)"),
        settled("it : (i n : ℕ) → Small n → Fits i\nit i n r = search (z≤)"),
        settled(&format!(
        })
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (it is made, and to no avail)
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Rejected);
    let (status, _, said) = told(
    let (status, notes, _) = told(
    let more = "axiom A1 : ℕ → Type 0\naxiom D1 : ℕ → Type 0\n\nrecord Pk (n : ℕ) : Type 0 where\n  pa : A1 n\n  pd : D1 n\n\n\
    let src = format!("{PRE}\n{text}\n");
    let told = |text: String| {
    })
    };
  suc : ℕ → ℕ
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n
  zero : ℕ
  z≤ : (n : ℕ) → zero ≤ n
"#;
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search L` settles an argument that the goal does not show from every premise that shows it (spec §4.13, "Unknowns"), end to end.
/// `scaled i ?n`: the first premise, `i ≤ ?n`, is closed by `p : i ≤ n`, which gives the wrong `n`; it is the second, `Small ?n`, that tells `m`, and then `i ≤ m` holds
/// A premise that only this search reaches may be the first record that the call meets: it is built. A listed term of which a fact that served in
/// It is a search of its own, made last and only at need: not where the first premise's ways lead on, and not where no rule keeps an unknown.
/// no unknown and transitivity proves it.
/// this search has come is not told as of no use. And the refusal's list of the goal's fields that were left is made as this search was.
/// Whether a refusal of `it`, which `text` declares, tells of that last search; `it`'s status and the kind of its first error.
axiom Fits : ℕ → Type 0
axiom scaled : (i n : ℕ) → i ≤ n → Small n → Fits i
axiom Small : ℕ → Type 0
axiom ≤-trans : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
const PRE: &str = r#"data ℕ : Type 0 where
data ◌≤◌ : ℕ → ℕ → Type 0 where
fn a_later_premise_settles_what_the_first_settles_wrongly() {
fn it_builds_records_and_credits_roots_and_the_refusal_asks_as_it_did() {
fn settled(text: &str) -> (usize, Status, Option<EK>) {
fn that_search_is_made_last_and_only_at_need() {
infix 4 ◌≤◌
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};
}
}
}
}
