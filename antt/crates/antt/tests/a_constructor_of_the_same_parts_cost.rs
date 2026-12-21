

















            "abbrev cnt : ℕ → L ℕ → ℕ → ℕ
            "abbrev cnt : ℕ → ℕ → ℕ
        "data T : Type 0 where
        )
        )
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        format!(
        format!(
        let c = check_file(&format!("{NATURALS}{text}"), stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        t.steps.elaboration + t.steps.kernel
    (0..n).fold("zero".to_string(), |k, _| format!("(suc {k})"))
    ));
    antt_terms::with_large_stack(move |stack| {
    assert!(cost < 10_000, "{cost}");
    assert!(small < 10_000 && large < 5 * small, "{small} {large}");
    grows_with_the_square(|n, next| {
    grows_with_the_square(|n, next| {
    let (small, large) = (at(20), at(40));
    let at = |n| steps(text(&numeral(n), &numeral(n + 1)));
    let cost = steps(format!(
    let depth = numeral(16);
    let list = (0..70).fold("nil".to_string(), |l, _| format!("(cons n {l})"));
    })
    });
    });
  cons : A → L A → L A
  leaf : T
  nil : L A
  node : T → T → T
  suc : ℕ → ℕ
  zero : ℕ
"
"
"
";
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A recursion whose two calls differ in an argument that is built from a variable. A constructor over the same parts is one value, so each call
//! is made once.
/// `wrap` fails late, `ignores` is unfolded, and the two trees of 2¹⁶ calls are never compared.
/// A long list of a variable on both sides is one value now. It spends the allowance of decisions in place as the walk along two lists did, so the attempt on
/// The steps of `t` in `text`, in its elaboration and in the kernel's check together.
/// The variable tells the parameter of the first cell's type, and each cell that of the next.
/// Twice the number: four times the calls, and not a doubling at each unit.
abbrev ignores : T → ℕ
abbrev tree : ℕ → ℕ → T
abbrev wrap : L ℕ → ℕ → ℕ → T
abbrev ◌+◌ : ℕ → ℕ → ℕ
cnt (suc n) l x = cnt n l x + cnt n (cons x l) x
cnt (suc n) x = cnt n x + cnt n (suc x)
cnt zero l x = x
cnt zero x = x
const NATURALS: &str = "data ℕ : Type 0 where
data L {ℓ} (A : Type ℓ) : Type ℓ where
fn a_cell_over_a_variable_and_a_list_is_one_value() {
fn a_long_value_that_is_equal_at_sight_spends_what_its_walk_spent() {
fn a_successor_of_a_variable_is_one_value() {
fn grows_with_the_square(text: impl Fn(&str, &str) -> String) {
fn numeral(n: usize) -> String {
fn steps(text: String) -> u64 {
ignores t = zero
infixl 6 ◌+◌
suc n + m = suc (n + m)
t : (P : ℕ → Type 0) (n : ℕ) → P (ignores (wrap {list} zero {depth})) → P (ignores (wrap {list} (suc zero) {depth}))
t : (P : ℕ → Type 0) → ((k : ℕ) → P (cnt {next} k)) → (k : ℕ) → P (cnt {n} k + cnt {n} (suc k))
t : (P : ℕ → Type 0) → ((k : ℕ) → P (cnt {next} nil k)) → (k : ℕ) → P (cnt {n} nil k + cnt {n} (cons k nil) k)
t P h k = h k
t P h k = h k
t P n h = h
tree x (suc d) = node (tree (x + x) d) (tree (suc (x + x)) d)
tree x zero = leaf
use antt_elab::session::{Status, check_file};
wrap xs b d = tree b d
zero + m = m
}
}
}
}
}
}
