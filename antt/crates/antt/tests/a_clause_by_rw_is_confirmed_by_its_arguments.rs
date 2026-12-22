







                "record R{k} (a : ℕ) : Type 0 where\n  one : (n : ℕ) → Path ℕ (f n) a → R{below} a\n  other : (n : ℕ) → Path ℕ a (f n) → R{below} a\n\n"
            "{HEAD}{nest}t : (a b : ℕ) → Path ℕ a b → R{depth} b → Side → R{depth} a\nt a b e h left = rw e h\nt a b e h right = simp e h\n
            )
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            format!(
            let below = k - 1;
            let t = checked.decls.iter().find(|d| d.name == name).expect(name);
            t.steps.kernel
        );
        let checked = antt_elab::session::check_file(&text, stack);
        let level = |k: usize| {
        let nest: String = (1..=depth).map(level).collect();
        let of = |name| {
        let text = format!(
        of("t") + of("u")
        };
        };
    antt_terms::with_large_stack(move |stack| {
    assert!(large < 2 * small, "{small} at depth 2, {large} at depth 8");
    let (small, large) = (steps(2), steps(8));
    })
  left right : Side
  same : Path ℕ (f a) (f a)
  suc : ℕ → ℕ
  u : Side → W a\n  u left = simp (is, e) h\n  u right = simp (is, e) h\n"
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The question whether a clause holds costs little where its right side is an `rw` or a `simp`.
/// Compared leaf by leaf, each level doubles the cost.
/// The kernel's steps for clauses that rewrite in a nest of records and functions of the given depth, two of them after a step by `↔`.
const HEAD: &str = "\
data Side : Type 0 where
data ℕ : Type 0 where
f : ℕ → ℕ
f n = n
fn a_deeper_goal_costs_no_more() {
fn steps(depth: usize) -> u64 {
mod _ (W : ℕ → Type 0) (g : ℕ → ℕ) (is : (x : ℕ) → (W x → R{depth} (g x)) × (R{depth} (g x) → W x)) (a b : ℕ) (e : Path ℕ (g a) b) (h : R{depth} b) where
record R0 (a : ℕ) : Type 0 where
}
}
