




















            "λ γ{i}. let w{i} : St = step γ{i} {before} in (refl {{x = (rd two w{i}).due}}, {body})"
            .expect("the text declares it");
            .find(|d| d.name == "goal")
            format!("w{}", i - 1)
            String::from("u")
        "(suc ".repeat(levels),
        ")".repeat(levels)
        "{HEAD}goal : (u : St) → at {}zero{} u\ngoal u = {body}\n",
        (goal.steps.elaboration, goal.steps.kernel)
        );
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        body = format!(
        let before = if i == 1 {
        let checked = check_file(&src, stack);
        let goal = (checked.decls.iter())
        } else {
        };
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(2 * e2 < 5 * e1 && 2 * e3 < 5 * e2, "{e1}, {e2}, {e3}");
    assert!(2 * k2 < 5 * k1 && 2 * k3 < 5 * k2, "{k1}, {k2}, {k3}");
    for i in (1..=levels).rev() {
    let [(e1, k1), (e2, k2), (e3, k3)] = [32, 64, 128].map(proof);
    let mut body = String::from("tt");
    let src = format!(
    }
    })
  [] : St
  due : ℕ
  name : ℕ
  suc : ℕ → ℕ
  tt : Unit
  zero : ℕ
  ◌∷◌ : Cell → St → St
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `(hd (tl (tl (tl w)))).name`: one head, so conversion tries the two spines. Walked from the left, that compares `tl (tl w)` with
//! `refl` has `(rd 2 w).due` compared with `(rd 3 w).name`. Unfolded a little, those are `(hd (tl (tl w))).due` and
//! `tl (tl (tl w))`, which descends through every state down to the first before it fails; and only then are `.due` and `.name` seen
//! The text is the cut of a shape that a borrow checker printed. A state is a list of cells, read by `rd` and
//! to differ. So each level cost as much as all the levels before it.
//! Two calls of one definition whose spines are apart on sight get no attempt on their arguments.
//! two fields agree, which `refl` proves. A `let` names each state, so the proof's term grows with its levels.
//! written by `wr`. Each level binds a `γ`, writes it into one field of cell 2 and into another field of cell 3, and asks that the
/// The elaboration steps and the kernel's of the proof at `levels` levels, which is admitted.
/// Twice the levels take less than two and a half times the steps, in elaboration and in the kernel.
abbrev at : ℕ → St → Type 0
abbrev both : (St → Type 0) → St → Type 0
abbrev hd : St → Cell
abbrev rd : ℕ → St → Cell
abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
abbrev step : ℕ → St → St
abbrev three : ℕ
abbrev tl : St → St
abbrev two : ℕ
abbrev wr : ℕ → Cell → St → St
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
at (suc n) u = (γ : ℕ) → both (at n) (step γ u)
at zero u = Unit
both Ψ w = ((rd two w).due ≡ (rd three w).name) × Ψ w
const HEAD: &str = "\
data St : Type 0 where
data Unit : Type 0 where
data ℕ : Type 0 where
fn a_level_costs_the_same_however_many_lie_before_it() {
fn proof(levels: usize) -> (u64, u64) {
hd (x ∷ xs) = x
hd [] = record { due = zero ; name = zero }
infix 4 ◌≡◌
infixr 5 ◌∷◌
rd (suc n) u = rd n (tl u)
rd zero u = hd u
record Cell : Type 0 where
refl {x = x} = λ i. x
step γ u = wr two (record { due = γ ; name = (rd two u).name }) (wr three (record { due = (rd three u).due ; name = γ }) u)
three = suc two
tl (x ∷ xs) = xs
tl [] = []
two = suc (suc zero)
use antt_elab::session::{Status, check_file};
wr (suc n) c u = hd u ∷ wr n c (tl u)
wr zero c u = c ∷ tl u
}
}
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
