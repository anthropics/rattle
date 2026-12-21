























                "abbrev t{k} : Bool → ℕ → ℕ\nt{k} b x = elim b [ tt ↦ elim (t{before} tt x) [ zero ↦ zero | suc n ↦ suc n ] | ff ↦ t{before} ff x ]\n\n"
            "\
            "\
            )
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
            format!(
            let before = k - 1;
            let checked = antt_elab::session::check_file(&text, stack);
            let checked = antt_elab::session::check_file(&text, stack);
            let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
            let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
            t.steps.kernel
            t.steps.kernel
        "\
        "\
        "kernel steps: {left} with the eliminators on the left, {right} on the right"
        "kernel steps: {short} at 400, {long} at 800"
        "kernel steps: {short} at 400, {long} at 800"
        );
        );
        .collect();
        .collect();
        .collect();
        .map(|k| format!("abbrev e{k} : Bool → ℕ → ℕ\ne{k} x y = e{} x y\n\n", k - 1))
        .map(|k| format!("abbrev f{0} : ℕ → ℕ\nf{0} x = same (f{k} x)\n\n", k + 1))
        .map(|k| {
        2 * long < 5 * short,
        2 * long < 5 * short,
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        left.max(right) < 20_000,
        let checked = antt_elab::session::check_file(&text, stack);
        let checked = antt_elab::session::check_file(&text, stack);
        let numeral = "(suc ".repeat(n) + "zero" + &")".repeat(n);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        let text = format!(
        let text = format!(
        t.steps.kernel
        t.steps.kernel
        })
        })
        })
    );
    );
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(steps < 2_000, "kernel steps: {steps}");
    let (left, right) = (steps(piled, bare), steps(bare, piled));
    let (piled, bare) = ("e70 tt (t400 tt a)", "e70 ff (t400 ff a)");
    let (short, long) = (steps(400), steps(800));
    let (short, long) = (steps(400), steps(800));
    let cases = "as (λ y. ℕ) [ zero ↦ zero | suc n ↦ n ]";
    let doubled = "(dbl ".repeat(16) + "(suc zero)" + &")".repeat(16);
    let layers: String = (1..=400)
    let links: String = (0..n)
    let steps = antt_terms::with_large_stack(move |stack| {
    let steps = |left: &str, right: &str| {
    let steps = |n: usize| {
    let text = format!(
    let text = format!(
    let wrappers: String = (1..=70)
    })
    });
    };
    };
  ff : Bool
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  tt : Bool
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
"
"
"
"
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Conversion does not apply the waiting eliminators anew at each layer: past its last attempt, and where they wait on one of two definitions' calls.
/// `even n` against `older (even n)`: the newer call unfolds first, and an eliminator more waits on it at each layer.
/// Eliminators pile up on one side alone, once 70 wrappers have spent the attempts: the cost is linear, whichever side that is.
/// The kernel's steps on `f n a ≡ f n b`, where each `f` takes apart what the one before gives, and the first drops its argument.
/// Two eliminators wait on `newer a`, none on `older a`. Both come to `dear a` under those two, and meet there by name: its head form is not computed.
abbrev count : ℕ → ℕ → ℕ
abbrev dbl : ℕ → ℕ
abbrev dear : ℕ → ℕ
abbrev e0 : Bool → ℕ → ℕ
abbrev even : ℕ → ℕ
abbrev f0 : ℕ → ℕ
abbrev flip : ℕ → ℕ
abbrev newer : ℕ → ℕ
abbrev older : ℕ → ℕ
abbrev older : ℕ → ℕ
abbrev same : ℕ → ℕ
abbrev t0 : Bool → ℕ → ℕ
count (suc n) x = count n x
count zero x = x
data Bool : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
dear x = count {doubled} x
e0 x y = y
even (suc n) = flip (even n)
even zero = suc zero
f0 x = zero
flip (suc n) = zero
flip zero = suc zero
fn eliminators_on_one_side_alone_cost_alike_both_ways() {
fn eliminators_that_pile_up_against_another_definition_cost_in_proportion() {
fn steps(n: usize) -> u64 {
fn twice_the_layers_cost_twice_the_steps() {
fn two_calls_still_meet_by_name_under_the_eliminators() {
newer x = dear x
older x = elim (elim (dear x) {cases}) {cases}
older x = x
same (suc n) = suc n
same zero = zero
t : (a b : ℕ) → P (f{n} a) → P (f{n} b)
t : (P : ℕ → Type 0) → (a : ℕ) → P (older a) → P (elim (elim (newer a) {cases}) {cases})
t : (P : ℕ → Type 0) → P (even {numeral}) → P (older (even {numeral}))
t a b p = p
t P a p = p
t P a p = p
t P p = p
t0 b x = zero
{links}axiom P : ℕ → Type 0
{wrappers}{layers}t : (P : ℕ → Type 0) → (a : ℕ) → P ({left}) → P ({right})
}
}
}
}
}
