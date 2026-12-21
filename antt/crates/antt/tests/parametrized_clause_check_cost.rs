// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: the check that every written clause holds (docs/elaborator/s6-what-the-kernel-is-asked.md) does not compare all the cases of the function
//! once for each recursive call, which is the square of the number of clauses. Each text stands for the accepted fixture of clauses that its test names.

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n";
const TM: &str =
    "data Tm (A : Type 0) : Type 0 where\n  leaf : A → Tm A\n  op@ : Tm A → Tm A → Tm A\n";

/// The steps of `members`, elaboration and kernel together, where each line of `text` that has `@` is written `n` times.
fn steps_of(text: &str, n: usize, members: &'static [&'static str]) -> u64 {
    let times = |line: &str| if line.contains('@') { n } else { 1 };
    let lines = text
        .lines()
        .flat_map(|line| (0..times(line)).map(move |k| line.replace('@', &k.to_string()) + "\n"));
    let src = format!("{NAT}{}", lines.collect::<String>());
    antt_terms::with_large_stack(move |stack| {
        let checked = antt_elab::session::check_file(&src, stack);
        assert!(checked.accepted(), "{:?}", checked.decls);
        let these = checked.decls.iter().filter(|d| members.contains(&&*d.name));
        these.map(|d| d.steps.elaboration + d.steps.kernel).sum()
    })
}

/// Twice the clauses take at most two and a half times the steps.
fn grows_with_its_clauses(text: &str, members: &'static [&'static str]) {
    let [small, large] = [48, 96].map(|n| steps_of(text, n, members));
    assert!(
        small > 0 && 2 * large <= 5 * small,
        "{small} steps at 48 clauses and {large} at 96:\n{text}"
    );
}

/// ParametrizedFunctionSharesItsEliminator
#[test]
fn a_parametrized_functions_clauses_are_checked_without_comparing_every_case_for_each_call() {
    let text = format!(
        "{TM}abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ l r) = suc (plus (size A l) (size A r))\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// PolymorphicFunctionSharesItsEliminatorAtInferredArguments
#[test]
fn nor_with_arguments_left_to_inference() {
    let text = format!(
        "{TM}abbrev size : {{A B : Type 0}} → (A → B) → (ℕ → B → B → B) → ℕ → Tm A → B\nsize f g d (leaf a) = f a\n\
         size f g d (op@ s t) = g (suc d) (size f g d s) (size f g d t)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// InferredIndexSolvedByARecursiveCall
#[test]
fn nor_with_a_call_in_the_solution_of_a_blank() {
    let text = format!(
        "{TM}data Tok (n : ℕ) : Type 0 where\n  tok : Tok n\nabbrev wrapP : {{n : ℕ}} → Tok n → ℕ\nwrapP t = zero\nabbrev mkT : (n : ℕ) → Tok n\nmkT n = tok\n\
         abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ s t) = plus (wrapP (mkT (size A s))) (size A t)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// LeadingArgumentInferredUnderADimension
#[test]
fn nor_with_a_leading_argument_inferred_under_a_dimension() {
    let text = format!(
        "{TM}abbrev size : {{A : Type 0}} → Tm A → 𝕀 → ℕ\nsize (leaf a) i = zero\nsize (op@ s t) i = plus (size s i) (size t i)\n"
    );
    grows_with_its_clauses(&text, &["size"]);
}

/// MutualBlockSharesItsCases: the members name one definition for each motive and case.
#[test]
