// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is left of a clause that has been taken is read back as the function's call.

use antt_elab::session::{Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data ⊥ : Type 0 where

abbrev absurd : {A : Type 0} → ⊥ → A
absurd z = elim z [ ]

data Act : Type 0 where
  goto : ℕ → Act
  fork : Act → Act → Act
  imp : Act → Act → Act

abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
Ok f zero x = ⊥
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y
Ok f (suc k) (imp x y) = Ok f k x → Ok f k y

";

/// The verdict on `w`, its steps, and its goals' types as they are shown.
fn checked(text: String) -> (Status, u64, Vec<String>) {
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file(&format!("{HEAD}{text}"), stack);
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
        let goals = (w.goals.iter().flat_map(|g| &g.goal))
            .map(|shown| shown.glued.clone())
            .collect();
        (w.status, w.steps.elaboration + w.steps.kernel, goals)
    })
}

/// Written out, the type of each component triples with each unit of the number. It is wanted as a blank's solution, as a motive, in a refusal, and as the
/// type of a blank or a hole. The first component's type is one call, and the second's a product of two.
#[test]
fn a_type_that_recurses_on_a_number_costs_the_number() {
    for (body, status) in [
        ("(absurd z, absurd z)", Status::Admitted),
        ("(elim z [ ], elim z [ ])", Status::Admitted),
        ("(_, _)", Status::Unsolved),
        ("(zero, absurd z)", Status::Rejected),
        ("(?, ?)", Status::HasHoles),
    ] {
        let (got, steps, goals) = checked(format!(
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (fork (goto 0) (fork (goto 1) (goto 2)))\nw f z = {body}\n"
        ));
        assert!(got == status && steps < 10_000, "{got:?}, {steps}: {body}");
        if status == Status::HasHoles {
            assert_eq!(
                goals,
                ["Ok f 58 (f 0)", "Ok f 58 (goto 1) × Ok f 58 (goto 2)"]
            );
        }
    }
}

/// The same as the type of a hypothesis, beneath which a blank, a hole, a `let` or a tactic stands.
#[test]
fn a_hypothesis_of_such_a_type_costs_the_number() {
    for body in ["absurd z", "?", "let u = h in u", "assumption", "search"] {
        let (status, steps, _) = checked(format!(
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (imp (goto 0) (goto 0))\nw f z = λ h. {body}\n"
        ));
        let passes = matches!(status, Status::Admitted | Status::HasHoles);
        assert!(passes && steps < 20_000, "{status:?}, {steps}: {body}");
    }
}

/// The clause names its call twice, once short of an argument. That function is the hypothesis, alone or applied to earlier arguments, and written out it doubled with each entry.
#[test]
fn a_hypothesis_that_is_a_function_is_its_call() {
    for (ty, bound, given, start) in [
        ("", "", "", ""),
        ("B → ", "m", "m", "no"),
        ("B → ", "m", "d", "no"),
        ("T → ", "m", "(over m)", "leaf"),
    ] {
        one_short(ty, bound, given, start);
    }
}

fn one_short(ty: &str, bound: &str, given: &str, start: &str) {
    let list = (0..20).fold("nil".to_string(), |rest, _| format!("(cons yes {rest})"));
    let (status, steps, _) = checked(format!(
        "\
data B : Type 0 where
  yes no : B

data T : Type 0 where
  leaf : T
  over : T → T

data L : Type 0 where
  nil : L
  cons : B → L → L

abbrev pick : B → T → T → T
pick yes a b = a
pick no a b = b

abbrev later : (B → T) → T
later f = f no

abbrev entry : L → {ty}B → T
entry nil {bound} v = leaf
entry (cons d r) {bound} v = pick v (over (later (entry r {given}))) (entry r {given} v)

step : (s : T) {{t : T}} → Id T s (over t) → B
step s e = yes

w : B
w = step (entry {list} {start} yes) refl
"
    ));
    assert!(
        status == Status::Admitted && steps < 10_000,
        "{steps}: {given}"
    );
}

/// The call names `z`, or a field of it, which its eliminator does not, and which `K` may not. So the eliminator is written out, and `K` is solved.
#[test]
fn a_call_that_names_more_than_its_eliminator_gives_way() {
    let (status, _, _) = checked(
        "\
abbrev Ok2 : ℕ → (ℕ → Act) → ℕ → Act → Type 0
Ok2 u f zero x = ⊥
Ok2 u f (suc k) (goto n) = Ok2 u f k (f n)
Ok2 u f (suc k) (fork x y) = Ok2 u f k x × Ok2 u f k y
Ok2 u f (suc k) (imp x y) = ⊥

w : (f : ℕ → Act) (p : (z : ℕ) → Ok2 z f 3 (fork (goto 0) (goto 0))) → ℕ
w f p = let K : Type 0 = _ in let q : ℕ → K = λ z. (p z).0 in zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
    let (status, _, _) = checked(
        "\
abbrev d : ℕ → ℕ → ℕ
d u zero = suc zero
d u (suc n) = suc (d u n)

w : ℕ → ℕ
w n = let K : ℕ → ℕ = _ in let q : (z : ℕ × ℕ) → Id ℕ (suc (K z.1)) (d z.0 (suc n)) = λ z. refl in zero
"
        .into(),
    );
    assert_eq!(status, Status::Admitted);
}

/// The text of `h` names `u`, and computing drops it. As an argument of the call it would be a tree of 2⁴⁰ leaves, so the eliminator is written out.
#[test]
fn a_call_that_is_larger_than_its_eliminator_gives_way() {
    let lets: String = (1..=40)
        .map(|i| format!("let t{i} : T = node t{0} t{0} in ", i - 1))
        .collect();
    let (status, steps, _) = checked(format!(
        "\
data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev h : T → ℕ → ℕ
h u zero = let v : T = u in suc zero
h u (suc n) = suc (h u n)

abbrev wide : T → ℕ → ℕ
