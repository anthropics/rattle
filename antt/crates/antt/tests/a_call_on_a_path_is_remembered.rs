








        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        let checked = antt_elab::session::check_file(&text, stack);
        let number = format!("{}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!("{HEAD}t : Id B (twice {number} (λ i. yes)) yes\nt = refl\n");
        t.steps.kernel
    antt_terms::with_large_stack(move |stack| {
    assert!(large < 4 * small, "{small} at 8, {large} at 16");
    let (small, large) = (steps(8), steps(16));
    })
  suc : ℕ → ℕ
  yes no : B
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A call is remembered whatever the forms of its arguments: here one is a path.
/// The kernel's steps for a recursion of the given depth that hands a path on, twice at each level.
abbrev both : B → B → B
abbrev Loop : Type 0
abbrev twice : ℕ → Loop → B
both no b = no
both yes b = b
const HEAD: &str = "\
data B : Type 0 where
data ℕ : Type 0 where
fn steps(depth: usize) -> u64 {
fn twice_the_depth_costs_about_twice_as_much() {
Loop = (i : 𝕀) → B [ i = 0 ↦ yes | i = 1 ↦ yes ]
twice (suc n) p = both (twice n p) (twice n p)
twice zero p = p 0
}
}
