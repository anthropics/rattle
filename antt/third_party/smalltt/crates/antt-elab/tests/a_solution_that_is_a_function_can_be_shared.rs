




















            .expect("the text declares it");
            .expect("the text declares it");
            .find(|d| d.name == "goal")
            .find(|d| d.name == "goal")
        "(cons tt ".repeat(n),
        ")".repeat(n)
        ")".repeat(rules)
        "\
        "seq rule (".repeat(rules),
        "{HEAD}goal : Unit\ngoal =\n  let v = {}nil{} in\n  tt\n",
        (goal.steps.elaboration, goal.steps.kernel)
        (goal.steps.elaboration, goal.steps.kernel)
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        let checked = check_file(&src, stack);
        let checked = check_file(&src, stack);
        let goal = (checked.decls.iter())
        let goal = (checked.decls.iter())
    );
    );
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(e12 < 20_000 && k12 < 30_000, "{e12}, {k12}");
    assert!(e120 < 4 * e60 && e240 < 4 * e120, "{e60}, {e120}, {e240}");
    assert!(e24 < 4 * e12 && k24 < 4 * k12, "{e12}, {e24}; {k12}, {k24}");
    assert!(k120 < 4 * k60 && k240 < 4 * k120, "{k60}, {k120}, {k240}");
    let [(e12, k12), (e24, k24)] = [12, 24].map(derivation);
    let [(e60, k60), (e120, k120), (e240, k240)] = [60, 120, 240].map(vector);
    let src = format!(
    let src = format!(
    })
    })
  let d = {}done{} in
  mkS : (φ : Tf) → Stmt φ
  mkT : (Φ : Tf) → Typed Φ
  suc : ℕ → ℕ
  tt
  tt : Unit
  tt : Unit
  zero : ℕ
",
";
#[test]
#[test]
// Modified by Anthropic, 2026-12-13
//!
//! `cons` is a blank, solved by `λ N s z. s (?next N s z)`: a function, which names the next blank. Written out, each holds all that follow
//! it, so n of them take n² nodes.
//! The text is Kovács's `vecTest` (smalltt's `bench/asymptotics`) with the lengths written as raw Church numerals. The length of the k-th
//! What a chain of solutions that are functions costs.
/// `λ Ψ u. ℕ → ?next Ψ (add u (add u u))`: a function, applied beyond its telescope to an argument that is no variable.
/// A known cost: the lengths are written out, so the steps go by the square (13,875, 46,605 and 166,065), and no faster.
/// A rule carries a predicate transformer that mentions the state three times, with a rigid former
/// As graphs they go by the square, a known cost: 3,230 + 237 at twelve rules, 586,880 + 45,762 at 192.
/// over what comes next. `seq` composes them, and the transformer of the rest is a blank at each step, solved by
/// The elaboration steps and the kernel's of a vector of `n` elements, which is admitted.
/// Written out, each β copied `add u (add u u)` three times: 7,353,782 + 16,211,288 steps at twelve rules.
abbrev add : ℕ → ℕ → ℕ
abbrev CNat : Type 1
abbrev cons : {A : Type 0} {n : CNat} → A → Vec A n → Vec A (λ N s z. s (n N s z))
abbrev nil : {A : Type 0} → Vec A (λ N s z. z)
abbrev Tf : Type 1
abbrev Vec : Type 0 → CNat → Type 1
add (suc x) y = suc (add x y)
add zero y = y
CNat = (N : Type 0) → (N → N) → N → N
cons x xs = λ W c z. c _ x (xs W c z)
const HEAD: &str = "\
data Stmt : Tf → Type 1 where
data Typed : Tf → Type 1 where
data Unit : Type 0 where
data Unit : Type 0 where
data ℕ : Type 0 where
done : Typed (λ Ψ. Ψ)
done = mkT (λ Ψ. Ψ)
fn a_chain_of_functions_grows_with_the_square_of_its_length_at_most() {
fn a_chain_of_transformers_grows_by_no_factor_a_rule() {
fn derivation(rules: usize) -> (u64, u64) {
fn vector(n: usize) -> (u64, u64) {
goal : (p q : ℕ) → Unit
goal p q =
nil = λ W c z. z
rule : Stmt (λ Ψ u. ℕ → Ψ (add u (add u u)))
rule = mkS (λ Ψ u. ℕ → Ψ (add u (add u u)))
seq : {{φ Φ : Tf}} → Stmt φ → Typed Φ → Typed (λ Ψ. φ (Φ Ψ))
seq {{φ}} {{Φ}} s t = mkT (λ Ψ. φ (Φ Ψ))
Tf = (ℕ → Type 0) → ℕ → Type 0
use antt_elab::session::{Status, check_file};
Vec A n = (W : CNat → Type 0) → ((m : CNat) → A → W m → W (λ N s z. s (m N s z))) → W (λ N s z. z) → W n
}
}
}
}
