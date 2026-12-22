










            antt_elab::session::check_file(&format!("{PRELUDE}{}", t.replace('#', &number)), stack);
        "t : (a : 𝕀) → Id ℕ (first # (hcom 0 1 (nest #) [ a = 0 ↦ _. nest # ])) zero\nt a = refl\n";
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        d.steps.kernel
        let checked =
        let d = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let number = format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    antt_terms::with_large_stack(move |stack| {
    assert!(large < 3 * small, "{small} at 200 layers, {large} at 400");
    assert!(large < 4 * small, "{small} at 8 levels, {large} at 16");
    let (small, large) = (steps(t, 200), steps(t, 400));
    let (small, large) = (steps(t, 8), steps(t, 16));
    let t =
    let t = "t : Id ℕ (wrapped #) #\nt = refl\n";
    })
  fst : A
  snd : B
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guards for `hcom`: at a record nested in its own first field, and round a closed unary number.
/// The kernel's steps for `t`, whose text has the unary number `n` for each `#`.
/// Twice the layers may not cost three times as much. (If each composite walks the layers beneath it, they cost four times.)
/// Twice the levels may not cost four times as much. (With fillers computed at once, each level doubles the cost.)
abbrev first : (n : ℕ) → Nest n → ℕ
abbrev nest : (n : ℕ) → Nest n
abbrev Nest : ℕ → Type 0
abbrev wrapped : ℕ → ℕ
const PRELUDE: &str = "\
data ℕ : Type 0 where
first (suc n) x = first n x.fst
first zero x = x
fn at_a_record_nested_in_its_first_field() {
fn round_each_layer_of_a_closed_number() {
fn steps(t: &'static str, n: usize) -> u64 {
Nest (suc n) = Pair (Nest n) ℕ
nest (suc n) = record { fst = nest n; snd = zero }
nest zero = zero
Nest zero = ℕ
record Pair (A B : Type 0) : Type 0 where
wrapped (suc n) = hcom 0 1 (suc (wrapped n)) [ ]
wrapped zero = zero
}
}
}
