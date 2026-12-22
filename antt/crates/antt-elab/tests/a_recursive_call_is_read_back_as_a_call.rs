



















































                ["Ok f 58 (f 0)", "Ok f 58 (goto 1) × Ok f 58 (goto 2)"]
                goals,
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (fork (goto 0) (fork (goto 1) (goto 2)))\nw f z = {body}\n"
            "w : (f : ℕ → Act) → ⊥ → Ok f 60 (imp (goto 0) (goto 0))\nw f z = λ h. {body}\n"
            "{BIG}\
            );
            .collect();
            .map(|shown| shown.glued.clone())
            assert_eq!(
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "{BIG}\
        "{steps}: {given}"
        ("", "", "", ""),
        ("(?, ?)", Status::HasHoles),
        ("(_, _)", Status::Unsolved),
        ("(absurd z, absurd z)", Status::Admitted),
        ("(elim z [ ], elim z [ ])", Status::Admitted),
        ("(zero, absurd z)", Status::Rejected),
        ("B → ", "m", "d", "no"),
        ("B → ", "m", "m", "no"),
        ("T → ", "m", "(over m)", "leaf"),
        (w.status, w.steps.elaboration + w.steps.kernel, goals)
        ));
        ));
        ));
        .collect();
        .into(),
        .into(),
        .into(),
        .into(),
        .into(),
        .into(),
        .map(|i| format!("let t{i} : T = node t{0} t{0} in ", i - 1))
        assert!(got == status && steps < 10_000, "{got:?}, {steps}: {body}");
        assert!(passes && steps < 20_000, "{status:?}, {steps}: {body}");
        assert_eq!(status, Status::Admitted, "{stated}");
        format!("(a m : ℕ) → Path ℕ ({cases}) m → Path ℕ (nth big 1 a) m"),
        format!("(a m : ℕ) → Path ℕ ({cases}) m → Path ℕ (nth big 2 (suc a)) (suc m)"),
        format!("(b : ℕ) (m : ℕ → ℕ) → Path (ℕ → ℕ) (λ a. {cases}) m → Path (ℕ → ℕ) (nth big 1) m"),
        if status == Status::HasHoles {
        let (got, steps, goals) = checked(format!(
        let (status, _, _) = checked(format!(
        let (status, steps, _) = checked(format!(
        let checked = check_file(&format!("{HEAD}{text}"), stack);
        let goals = (w.goals.iter().flat_map(|g| &g.goal))
        let passes = matches!(status, Status::Admitted | Status::HasHoles);
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
        one_short(ty, bound, given, start);
        status == Status::Admitted && steps < 10_000,
        }
    ));
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    // (`simp` asks how a place is written by a reading that writes constructors as a tree, and takes no turns)
    // (by clauses: the number is computed only while the second eliminator's cases are read)
    // (each takes three arguments, so that one clause serves)
    [ zero ↦ λ z. ℕ
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(status == Status::Admitted && steps < 100_000, "{steps}");
    assert!(status == Status::Admitted && steps < 10_000, "{steps}");
    assert!(status == Status::Admitted && steps < 10_000, "{steps}");
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    for (body, status) in [
    for (ty, bound, given, start) in [
    for body in ["absurd z", "?", "let u = h in u", "assumption", "search"] {
    for stated in [
    let (status, _, _) = checked(
    let (status, _, _) = checked(
    let (status, _, _) = checked(
    let (status, _, _) = checked(
    let (status, _, _) = checked(
    let (status, _, _) = checked(
    let (status, steps, _) = checked(format!(
    let (status, steps, _) = checked(format!(
    let (status, steps, _) = checked(format!(
    let (status, steps, _) = checked(format!(
    let cases = "elim a as (λ _. ℕ) [ zero ↦ big | suc s ↦ suc zero ]";
    let lets: String = (1..=40)
    let list = (0..20).fold("nil".to_string(), |rest, _| format!("(cons yes {rest})"));
    | suc (m → hm) ↦ λ z. elim z as (λ x. Type 0) [ zero ↦ g (hk m) × ℕ | suc (c → hc) ↦ (g (hk m) × hm c) × ℕ ] ] ]) y z
    }
    }
    }
    }
    })
  [ zero ↦ λ y z. ℕ
  cons : B → L → L
  fork : Act → Act → Act
  goto : ℕ → Act
  imp : Act → Act → Act
  leaf : T
  leaf : T
  leaf : T
  nil : L
  node : T → T → T
  node : T → T → T
  over : T → T
  rf : Eq x x
  suc : ℕ → ℕ
  yes no : B
  zero : ℕ
  | suc (k → hk) ↦ λ y. elim y as (λ x. ℕ → Type 0)
"
"
"
"
"
"
"
"
"
"
"
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is left of a clause that has been taken is read back as the function's call.
/// `cc` opens the call to see its eliminator, of which `h` speaks. Written as the call again, it would show nothing. So too where the call lacks its last argument, or leaves the eliminator under a constructor.
/// `hlevel` looks for a premise's type among the parts of the goal's head form, and finds it in the eliminator's cases, with no normal form.
/// `y` is solved by a term that may not name `k`. The call names it and computing drops it, so the match goes down through the call, a layer at a time.
/// A number whose normal form no tactic reads to its end.
/// The call names `z`, or a field of it, which its eliminator does not, and which `K` may not. So the eliminator is written out, and `K` is solved.
/// The clause names its call twice, once short of an argument. That function is the hypothesis, alone or applied to earlier arguments, and written out it doubled with each entry.
/// The same as the type of a hypothesis, beneath which a blank, a hole, a `let` or a tactic stands.
/// The second eliminator lacks its last argument, so it is written out. Under its case's binders `hm` is a variable, and the third eliminator, which names it, is no call of `R`.
/// The side that `rw` looks for is stuck on an abstract function's call, which is not the last argument of `f`. So the call's arguments do not line up with the value's frames.
/// The text of `h` names `u`, and computing drops it. As an argument of the call it would be a tree of 2⁴⁰ leaves, so the eliminator is written out.
/// The verdict on `w`, its steps, and its goals' types as they are shown.
/// type of a blank or a hole. The first component's type is one call, and the second's a product of two.
/// Written out, the type of each component triples with each unit of the number. It is wanted as a blank's solution, as a motive, in a refusal, and as the
abbrev absurd : {A : Type 0} → ⊥ → A
abbrev All : (ℕ → Type 0) → ℕ → Act → Type 0
abbrev big : ℕ
abbrev d : ℕ → ℕ → ℕ
abbrev entry : L → {ty}B → T
abbrev f : ℕ → ℕ → ℕ
abbrev g : T → ℕ → ℕ → ℕ
abbrev h : T → ℕ → ℕ
abbrev h : ℕ → ℕ → ℕ → ℕ
abbrev later : (B → T) → T
abbrev nth : ℕ → ℕ → ℕ → ℕ
abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
abbrev Ok2 : ℕ → (ℕ → Act) → ℕ → Act → Type 0
abbrev pick : B → T → T → T
abbrev R : ((ℕ → Type 0) → Type 0) → ℕ → ℕ → ℕ → Type 0
abbrev R3 : (ℕ → Type 0) → ℕ → ℕ → ℕ → Type 0
abbrev same : {A : Type 0} → A → A
abbrev second : ℕ → ℕ → ℕ
abbrev times : ℕ → ℕ
abbrev twice : ℕ → ℕ
abbrev wide : T → ℕ → ℕ
abbrev wide : T → ℕ → ℕ → ℕ
absurd z = elim z [ ]
All F (suc k) (fork x y) = All F k x × All F k y
All F (suc k) (goto n) = F k
All F (suc k) (imp x y) = All F k y
All F zero x = F zero
axiom all_prop : (F : ℕ → Type 0) (k : ℕ) (x : Act) → IsProp (F k) → ((y : Act) → IsProp (All F k y)) → IsProp (All F (suc k) x)
axiom P : ℕ → ℕ → Type 0
axiom P_prop : (m n : ℕ) → IsProp (P m n)
big = times 24
const BIG: &str = "\
const HEAD: &str = "\
d u (suc n) = suc (d u n)
d u zero = suc zero
data Act : Type 0 where
data B : Type 0 where
data Eq (x : ℕ) : ℕ → Type 0 where
data L : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data ℕ : Type 0 where
data ⊥ : Type 0 where
entry (cons d r) {bound} v = pick v (over (later (entry r {given}))) (entry r {given} v)
entry nil {bound} v = leaf
f (suc s) (suc k) = f s k
f x zero = zero
f zero (suc k) = k
fn a_call_that_is_larger_than_its_eliminator_gives_way() {
fn a_call_that_names_more_than_its_eliminator_gives_way() {
fn a_hypothesis_of_such_a_type_costs_the_number() {
fn a_hypothesis_that_is_a_function_is_its_call() {
fn a_match_goes_down_through_a_call_to_lose_a_name() {
fn a_type_that_recurses_on_a_number_costs_the_number() {
fn checked(text: String) -> (Status, u64, Vec<String>) {
fn hlevel_finds_the_parts_of_a_head_form() {
fn one_short(ty: &str, bound: &str, given: &str, start: &str) {
fn rw_at_a_call_that_is_stuck_on_an_abstract_one() {
fn under_a_cases_own_binders_an_eliminator_is_no_call() {
fn what_cc_has_opened_stays_open() {
g : ℕ → ℕ
g n = zero
g u (suc n) (suc x) = suc (g u n x)
g u (suc n) zero = let v : T = u in zero
g u zero x = let v : T = u in x
h u (suc n) (suc x) = h u n x
h u (suc n) = suc (h u n)
h u (suc n) zero = second u zero
h u zero = let v : T = u in suc zero
h u zero x = second u zero
later f = f no
nth t (suc k) (suc s) = suc (nth t k s)
nth t (suc k) zero = t
nth t zero s = zero
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f (suc k) (imp x y) = Ok f k x → Ok f k y
Ok f zero x = ⊥
Ok2 u f (suc k) (fork x y) = Ok2 u f k x × Ok2 u f k y
Ok2 u f (suc k) (goto n) = Ok2 u f k (f n)
Ok2 u f (suc k) (imp x y) = ⊥
Ok2 u f zero x = ⊥
pick no a b = b
pick yes a b = a
pred-of : {{k : ℕ}} (m : ℕ) → Id ℕ m (suc k) → ℕ
pred-of {{k = k}} m e = k
R g n y z = (elim n as (λ x. ℕ → ℕ → Type 0)
R3 g (suc k) (suc m) (suc c) = ((g m × R3 g k m c) × R3 g (suc k) m c) × ℕ
R3 g (suc k) (suc m) zero = (g m × R3 g k m zero) × ℕ
R3 g (suc k) zero z = g k
R3 g zero y z = ℕ
same u = u
second a b = b
step : (s : T) {{t : T}} → Id T s (over t) → B
step s e = yes
times (suc n) = twice (times n)
times zero = suc zero
twice (suc n) = suc (suc (twice n))
twice zero = zero
use antt_elab::session::{Status, check_file};
w : (f : ℕ → Act) (p : (z : ℕ) → Ok2 z f 3 (fork (goto 0) (goto 0))) → ℕ
w : (g : (ℕ → Type 0) → Type 0) (y : ℕ) → R g 3 (suc y) zero → g (R g 2 y)
w : (g : ℕ → Type 0) (y : ℕ) → ℕ
w : (P : ℕ → Type 0) (a m : ℕ) → Path ℕ (f (g a) 2) m → P m → P (f (g a) 2)
w : (t : T) (x y : ℕ) → Path ℕ (wide t 2 x) y → Path ℕ (wide t 3 (suc x)) (suc y)
w : (x : Act) → IsProp (All (P big) 6 x)
w : (x y : ℕ) (k : ℕ → ℕ) → Eq y (h (k zero) 3 x) → ℕ
w : B
w : T → ℕ → ℕ
w : {stated}
w : ℕ → ℕ
w = step (entry {list} {start} yes) refl
w a m h = cc
w f p = let K : Type 0 = _ in let q : ℕ → K = λ z. (p z).0 in zero
w g y = let x : ℕ = suc zero in let q : R3 g (suc (suc x)) (suc y) zero → ℕ = λ p. let a = p.0 in let b = a.1 in zero in zero
w g y p = same p.0
w n = let K : ℕ → ℕ = _ in let q : (z : ℕ × ℕ) → Id ℕ (suc (K z.1)) (d z.0 (suc n)) = λ z. refl in zero
w P a m e h = rw e h
w t n = pred-of (wide t n) refl
w t x y e = simp e
w x = hlevel (all_prop, P_prop)
w x _ k rf = zero
wide t0 n = {lets}h t40 (suc n)
wide t0 n x = {lets}g t40 n x
}
}
}
}
}
}
}
}
}
}
}
}
