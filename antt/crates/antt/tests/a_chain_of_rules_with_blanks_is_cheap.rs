




















            "{short:?} at 4, {long:?} at 8, over {result}"
            (0..2).all(|k| long[k] < 8 * short[k]),
        "knowing step _ step_good (λ a h. ".repeat(links)
        "then step _ step_good (λ _. ".repeat(links)
        "{PRELUDE}step : M ℕ
        "{PRELUDE}t : (step : M {result}) (step_good : Good step) (ret_good : (A : Type 0) (a : A) → Good (ret a)) → Good {{A = ℕ}} ({program})
        "{short:?} at 4, {long:?} at 8"
        "{}ret_good ℕ zero{close}",
        "{}λ s k. k{close}",
        (0..2).all(|k| long[k] < 8 * short[k]),
        );
        [t.steps.elaboration, t.steps.kernel]
        assert!(
        assert_eq!(t.status, Status::Admitted, "{t:?}");
        checked.decls.last().expect("t").auxiliary.len()
        let (short, long) = (steps(result, 4), steps(result, 8));
        let checked = check_file(&text, stack);
        let checked = check_file(&text, stack);
        let t = checked.decls.iter().find(|d| d.name == "t").expect("t");
    )
    );
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(definitions <= 1, "{definitions} definitions");
    by (ok a) t k = y a t k
    by : (o : Res A) (t : S) → Fits t → Fits (bind_res o g t).1
    by bad t k = k
    for result in ["ℕ", "S"] {
    format!(
    let [short, long] = [4, 8].map(|links| steps_of(under_hypotheses(links)));
    let close = ")".repeat(links);
    let close = ")".repeat(links);
    let definitions = antt_terms::with_large_stack(move |stack| {
    let program = format!("{}ret zero{close}", "bind step (λ _. ".repeat(links));
    let program = format!("{}ret zero{close}", "bind step (λ _. ".repeat(links));
    let proof = format!(
    let proof = format!(
    let text = format!(
    let text = under_hypotheses(24);
    steps_of(text)
    }
    })
    });
  bad : Res A
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  ok : A → Res A
  small : Small zero
  suc : ℕ → ℕ
  unread : ℕ
  where
  zero : ℕ
"
"
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A chain of `then`, each with a blank for the rest of the program. The blank is split by fields, and six fields name
//! the next blank. That blank is compared with the written program once, if the record of judgments finds the pair again.
/// Each blank's fields are read from one term, and none of those terms is made a definition.
/// The fields wait for their scope until the outermost rule ends. Run one by one, a link costs four times the one below.
/// The steps of elaboration and of the kernel for `links` rules over a step whose result has type `result`.
/// The text where each rule gives its rest a hypothesis, which the blank around it may not use, and the step is a sealed definition.
/// Twice the links may cost eight times the steps. Compared at each field instead, a link costs six times the one below.
abbrev bind : {A B : Type 0} → M A → (A → M B) → M B
abbrev bind_res : {A B : Type 0} → Res A → (A → M B) → M B
abbrev Fits : S → Type 0
abbrev Good : {A : Type 0} → M A → Type 0
abbrev M : Type 0 → Type 0
abbrev ret : {A : Type 0} → A → M A
bind r g s = bind_res (r s).0 g (r s).1
bind_res (ok a) g t = g a t
bind_res bad g t = (bad, t)
const PRELUDE: &str = "\
data Res (A : Type 0) : Type 0 where
data Small : ℕ → Type 0 where
data ℕ : Type 0 where
Fits s = Small s.f0 × Small s.f1 × Small s.f2 × Small s.f3 × Small s.f4 × Small s.f5
fn steps(result: &str, links: usize) -> [u64; 2] {
fn steps_of(text: String) -> [u64; 2] {
fn twice_the_links() {
fn twice_the_links_under_hypotheses() {
fn under_hypotheses(links: usize) -> String {
fn what_fields_share_is_written_out() {
Good r = (s : S) → Fits s → Fits (r s).1
M A = S → Res A × S
record S : Type 0 where
ret a s = (ok a, s)
step s = (ok zero, s)
t : (knowing : (r : M ℕ) (g : ℕ → M ℕ) → Good r → ((a : ℕ) → Small a → Good (g a)) → Good (bind r g)) (step_good : Good step) → Good {{A = ℕ}} ({program})
t knowing step_good = {proof}
t step step_good ret_good = {proof}
then : {A B : Type 0} (r : S → Res A × S) (g : A → S → Res B × S) → Good r → ((a : A) → Good (g a)) → Good (bind r g)
then {A} {B} r g x y s h = by (r s).0 (r s).1 (x s h)
use antt_elab::session::{Status, check_file};
}
}
}
}
}
}
