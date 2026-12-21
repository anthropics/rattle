// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A level that only a hole's filling can decide waits for that hole, as a blank does (spec §5.7, "A blank that hangs on a hole").

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i. a

subst {ℓ κ} : {A : Type ℓ} (P : A → Type κ) {a b : A} → a ≡ b → P a → P b
subst P p u = coe 0 1 (i. P (p i)) u

ph {ℓ κ} : {A : Type ℓ} → A → ℕ
ph a = zero

data U {ℓ} : Type ℓ where
  tt : U

abbrev k : (A : Type 0) → A → ℕ
k A a = zero

pc {ℓ κ} : Type (ℓ ⊔ κ) → ℕ
pc A = zero

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let allow_holes = true;
        check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// A hole for a family. The level of the family's universe stands in the hole's own type, and nowhere else: the declaration has a hole
/// and no obligation, it is admitted by its signature, and what uses it is checked. The level is listed with the goal.
#[test]
fn the_level_of_a_holes_own_type_waits_for_the_hole() {
    const OF: &str = "of {κ} : (ℕ → Type κ) → ℕ\nof P = zero\n\n";
    let c = check(&format!(
        "{OF}h : ℕ → ℕ\nh n = of ?\n\nuses : ℕ\nuses = h zero\n"
    ));
    let h = decl(&c, "h");
    assert_eq!(h.status, Status::HasHoles, "{:?}", h.obligations);
    assert!(h.obligations.is_empty(), "{:?}", h.obligations);
    let decides: Vec<&str> = (h.goals.iter().flat_map(|g| &g.decides))
        .map(|o| o.id.as_str())
        .collect();
    assert_eq!(decides.len(), 1, "{decides:?}");
    assert!(decides[0].starts_with("?ℓ"), "{decides:?}");
    assert_eq!(decl(&c, "uses").status, Status::Admitted);
    // the filled twin is admitted
    let c = check(&format!("{OF}h : ℕ → ℕ\nh n = of (λ _. ℕ)\n"));
    assert_eq!(decl(&c, "h").status, Status::Admitted);
    // (where a value of the family is held against a type, the level is that type's, whatever fills the hole)
    let c =
        check("h : (n m : ℕ) (P : ℕ → Type 0) → n ≡ m → P n → P m\nh n m P e u = subst ? e u\n");
    assert_eq!(decl(&c, "h").goals[0].goal_text(), "ℕ → Type 0");
}

/// A level that no filling of the hole can decide stays an obligation: it stands in nothing that is read for the hole. What uses the
/// declaration rests on a refusal. So it is in a declaration with no hole.
#[test]
fn a_level_that_the_hole_cannot_decide_is_still_told() {
    for text in [
        // (beside a hole that has nothing to do with it)
        "t : ℕ → ℕ\nt n = let a : ℕ = ? in ph n\n",
        // (in another argument of the call that the hole stands in)
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : ℕ → ℕ\nt n = two ? (ph n)\n",
        // (no hole)
        "t : ℕ → ℕ\nt n = ph n\n",
    ] {
        let c = check(&format!("{text}\nuses : ℕ\nuses = t zero\n"));
        let t = decl(&c, "t");
        let told = |o: &crate::report::Obligation| o.id.starts_with("?ℓ");
        assert!(t.obligations.iter().any(told), "{text}{:?}", t.obligations);
        assert!(!t.goals.iter().flat_map(|g| &g.decides).any(told), "{text}");
        assert_eq!(decl(&c, "uses").depends_on_refused, ["t"], "{text}");
    }
}

/// How many levels are listed under the goals of `d`, and how many are its obligations.
