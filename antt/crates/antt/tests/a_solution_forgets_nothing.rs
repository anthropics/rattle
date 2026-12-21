















                    "  let a{} = both {} {x} in\n",
                    first.replace('x', &x)
                    k + 1,
                "\
                (0..lets).map(link).collect::<String>()
                )
                format!(
                let x = format!("a{k}");
            ")".repeat(uses)
            "\
            ))
            let link = |k| {
            one.repeat(uses),
            steps(format!(
            };
        ))
        assert!(long < 5 * short, "{first}: {short} at 8 lets, {long} at 16");
        assert_eq!(t.status, antt_elab::session::Status::Admitted, "{t:?}");
        let (short, long) = (at(8), at(16));
        let at = |lets: usize| {
        let checked = antt_elab::session::check_file(&format!("{NUMBERS}{text}"), stack);
        let one = "and (id zero) p (q (again big) p) (";
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
        steps(format!(
        t.steps.elaboration
        };
    antt_terms::with_large_stack(move |stack| {
    assert!(twenty < 3 * one, "{one} at one use, {twenty} at twenty");
    for first in ["x", "(hcom 0 1 x [ ])"] {
    let (one, twenty) = (at(1), at(20));
    let at = |uses: usize| {
    }
    })
    };
  suc : ℕ → ℕ
  v : V n
  zero : ℕ
",
",
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What was computed before a blank was solved is kept, and what waited for the blank is computed once.
/// A chain of `let`s, each of which looks twice at the one before, is computed as far as a blank allows; then the blank is solved.
/// One hypothesis is used at a type that is spelled another way, with a blank solved before each use.
/// The steps of elaborating `t`, which is admitted.
abbrev add : ℕ → ℕ → ℕ
abbrev again : ℕ → ℕ
abbrev big : ℕ
abbrev both : ℕ → ℕ → ℕ
abbrev f : ℕ → ℕ
abbrev twice : ℕ → ℕ
add (suc n) m = suc (add n m)
add zero m = m
again (suc n) = suc (suc (again n))
again zero = zero
axiom and : ℕ → (p : P (again big)) → Q (again big) p → ℕ → ℕ
axiom g : {{n : ℕ}} → P (f n) → V n → ℕ
axiom id : {{A : Type 0}} → A → A
axiom P : ℕ → Type 0
axiom q : (n : ℕ) (p : P n) → Q n p
axiom Q : (n : ℕ) → P n → Type 0
big = twice (twice (twice (twice (twice (twice (twice (twice (suc zero))))))))
both (suc n) (suc m) = suc m
both (suc n) zero = zero
both zero m = m
const NUMBERS: &str = "\
data V (n : ℕ) : Type 0 where
data ℕ : Type 0 where
f a0 =
fn a_further_use_costs_little() {
fn steps(text: String) -> u64 {
fn what_waited_for_a_blank_is_computed_once() {
t : P (suc zero) → V (suc zero) → ℕ
t : P (twice big) → ℕ
t p = {}zero{}
t p w = g p w
twice n = add n n
{}  a{lets}
}
}
}
