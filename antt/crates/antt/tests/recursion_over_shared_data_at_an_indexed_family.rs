











        (t.status, t.steps.kernel)
        checked("Id Bit (all (full #)) on", 16),
        checked("Id Bit (all (full #)) on", 8),
        let checked = antt_elab::session::check_file(&text, stack);
        let number = format!("{}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!("{HEAD}t : {}\nt = refl\n", claim.replace('#', &number));
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(large.1 < 4 * small.1, "{small:?} at 8, {large:?} at 16");
    assert_eq!(checked(claim, 4).0, antt_elab::session::Status::Rejected);
    assert_eq!(large.0, antt_elab::session::Status::Admitted);
    let (small, large) = (
    let claim = "let t : Tree # = full # in Id Bit (both (all t) (both (all t) (other t))) on";
    })
  leaf : Bit → Tree zero
  node : {n : ℕ} → Tree n → Tree n → Tree (suc n)
  off on : Bit
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A recursion over shared data costs its nodes, not its paths, in an indexed family too.
/// The verdict on `claim`, with the unary number `depth` for `#`, and the kernel's steps.
/// Two functions walk the same nodes, and neither takes the other's answers.
abbrev all : {n : ℕ} → Tree n → Bit
abbrev both : Bit → Bit → Bit
abbrev full : (n : ℕ) → Tree n
abbrev other : {n : ℕ} → Tree n → Bit
all (leaf b) = b
all (node l r) = both (all l) (all r)
both off b = off
both on b = b
const HEAD: &str = "\
data Bit : Type 0 where
data Tree : ℕ → Type 0 where
data ℕ : Type 0 where
fn another_eliminator_has_its_own_answers() {
fn checked(claim: &'static str, depth: usize) -> (antt_elab::session::Status, u64) {
fn twice_the_depth_costs_about_twice_as_much() {
full (suc n) = let t : Tree n = full n in node t t
full zero = leaf on
other (leaf b) = off
other (node l r) = both (other l) (other r)
}
}
}
