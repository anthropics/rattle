






























                && said.contains(" — here `?0` is the `_` written at "),
             t : ℕ → ℕ\nt k = sq _ (let b : 𝕀 → ℕ = _ in let hh : {ty} = ?q in hh)\n"
            !said.contains("is the induction hypothesis of a field"),
            "sq : (b : 𝕀 → ℕ) → ((i j : 𝕀) → ℕ [ i = 0 ↦ b j | j = 0 ↦ b 0 ]) → ℕ\nsq b s = zero\n\n\
            "{said}"
            "{said}"
            ("Vec (?2 A k v) (?0 A k v)".into(), "A k v".into())
            ("Vec (?2 k v) (?0 k v)".into(), "!A k v".into())
            ("Vec (?2 k v) (?0 k v)".into(), "k v".into())
            ("Vec (?2 v k) (?0 v k)".into(), "!k' v k".into())
            .decls
            .expect("unnamed");
            .expect("x");
            .find(|d| d.name == "unnamed")
            .find(|e| e.name == "x")
            .iter()
            said.contains("where `suc (?0 t)` is wanted")
            second_goal(c, "matched"),
            second_goal(c, "named"),
            second_goal(c, "shadowed"),
            second_goal(c, "unnamed"),
        "{MORE}\
        "{MORE}\
        "{MORE}\
        )
        );
        );
        );
        );
        );
        );
        .collect::<Vec<_>>();
        .map(|e| format!("{}{}", if e.in_scope { "" } else { "!" }, e.name))
        assert!(
        assert!(
        assert!(!ty.contains('‹') && !lines.contains('‹'), "{ty} | {lines}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(goal(c, "f", 0), ("Px (f n)".into(), "n".into()));
        assert_eq!(goal(c, "frozen", 0), ("Px (?1 n m)".into(), "n m x".into()));
        assert_eq!(goal(c, "h", 0), ("Px (h (n m) m)".into(), "n m p".into()));
        assert_eq!(goal(c, "t", 0), (written.into(), "k b".into()))
        assert_eq!(x.ty.as_ref().expect("a type").glued, "ℕ");
        format!(
        g.goal.as_ref().expect("a type").glued.clone(),
        let (ty, lines) = goal(c, "g", 0);
        let d = c
        let d = c.decls.iter().find(|d| d.name == "frozen").expect("frozen");
        let d = c.decls.iter().find(|d| d.name == "g").expect("g");
        let said = d.errors[0].message.to_string();
        let x = (d.goals[0].context.iter())
        lines.join(" "),
        t : ℕ → ℕ\nt k = sq _ (let b : ℕ → ℕ = _ in let hh : (n : ℕ) → Vec ℕ (b n) = λ b. ?q in hh)\n";
    (
    )
    );
    );
    );
    // (not where another variable has its name)
    goal(c, name, 1)
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let g = &d.goals[k];
    let hidden = "sq : (b : ℕ → ℕ) → ((n : ℕ) → Vec ℕ (b n)) → ℕ\nsq b s = zero\n\n\
    let lines = (g.context.iter())
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRELUDE}{src}");
    let text = |ty: &str| {
    let written = "(i j : 𝕀) → ℕ [ i = 0 ↦ b j | j = 0 ↦ b 0 ]";
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    with(&src, |c| assert_eq!(goal(c, "u", 0).0, "Pr k (?1 k a p)"));
    with(&src, |c| {
    with(&src, |c| {
    with(&text(written), move |c| {
    with(hidden, |c| assert_eq!(goal(c, "t", 0).0, "Vec ℕ (?1 k b)"));
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    });
    });
    });
    });
    });
    });
    });
    };
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  leaf : T
  nil : Vec A zero
  node : T → T
  pr : (a b : ℕ) → Pr a b
  px : (n : ℕ) → Px n
  refl : (n : ℕ) → Eq n n
  sq : (t : T) (i : 𝕀) → T [ i = 0 ↦ node t | i = 1 ↦ t ]
  suc : ℕ → ℕ
  sup : (ℕ → W) → W
  tip : W
  tn : {{n : ℕ}} → Px n → Tn n
  zero : ℕ
"
"
"
";
";
";
";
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A metavariable is shown without the variables that no text can name at the place, so that what a goal shows can be pasted
//! back: antt reads `?0 k` as a blank if `k` is in scope.
/// A `let` that has come to a blank under λs names that blank in a goal, which then pastes.
/// A line of the context that holds a blank solved later is filled in, though another blank of the record stays open and was applied to
/// A message does not explain a name that it does not show.
/// A metavariable's solution may name what the printer left out of its arguments. Here the blank in the hole's type is solved after the hole is
/// An implicit argument that the clause names stays among the arguments. One that it does not name is left out of them, and keeps its line.
/// at the declaration's end shows the recursive call for the hypothesis, and has a name and a line for the field.
/// met, to the induction hypothesis that no pattern names, and to a field that the pattern leaves as `_`. The record that is filled in
/// pattern names.
/// So do a variable that a nearer binder of its spelling hides, an argument that a pattern has replaced, and an induction hypothesis that no
/// The same of its `k`-th goal, counted from 0.
/// The second print, by the saved names, leaves out what the first left out: `?0` is solved after the hole and `?1` stays open.
/// The type of `name`'s second goal, and the names of its context's lines, a `!` before each that is not in scope.
/// variables that have no line any more.
/// What such a goal shows is read back at its hole: the printed type is written as the type of a `let` around the term that stood there.
abbrev g : T → ℕ
const MORE: &str = "\
const PRELUDE: &str = "\
data Eq : ℕ → ℕ → Type 0 where
data Pr : ℕ → ℕ → Type 0 where
data Px : ℕ → Type 0 where
data T : Type 0 where
data Tn : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W : Type 0 where
data ℕ : Type 0 where
f (suc n) = pair ? (refl (f n))
f : ℕ → ℕ
f zero = zero
fn a_let_that_is_a_blank_under_lambdas_names_it() {
fn a_line_is_filled_in_beside_a_blank_that_stays_open() {
fn a_message_explains_no_variable_that_was_left_out() {
fn an_implicit_that_the_clause_does_not_name_is_left_out() {
fn goal(c: &Checked, name: &str, k: usize) -> (String, String) {
fn second_goal(c: &Checked, name: &str) -> (String, String) {
fn the_print_at_the_declarations_end_leaves_the_same_out() {
fn what_is_hidden_or_replaced_is_left_out() {
fn what_the_goal_shows_is_read_back() {
fn what_was_left_out_has_its_name_and_its_line_if_a_solution_names_it() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
frozen (suc n) m = on2 (λ x. ?) m
frozen : ℕ → ℕ → ℕ
frozen zero m = zero
g (node t) = suc _
g (sq t i) = zero
g (suc _) = tn ?
g : (n : ℕ) → Tn n
g leaf = zero
g zero = tn (px zero)
h (sup n) m = let p : (ℕ → ℕ) → ℕ = λ k. h (n (k m)) m in pair ? (refl (p (λ z. z)))
h : W → ℕ → ℕ
h tip m = zero
matched (suc k) v = pick ?a ?b
matched : (k : ℕ) → Vec ℕ k → ℕ
matched zero v = zero
named : {A : Type 0} (k : ℕ) → Vec A k → ℕ
named {A = A} k v = pick ?a ?b
on2 : {{A : Type 0}} {{n : ℕ}} → (A → Px n) → A → ℕ
on2 g a = zero
pair : {{a : ℕ}} → Px a → Eq a a → ℕ
pair p e = zero
pick : {A : Type 0} (n : ℕ) → Vec A n → ℕ
pick n v = n
shadowed : (k : ℕ) → Vec ℕ k → ℕ
shadowed k v = let g : ℕ → ℕ = λ k. pick ?a ?b in g zero
two : {{a b : ℕ}} → Pr a b → Px a → ℕ
two r p = zero
u : {{A : Type 0}} (k : ℕ) → A → Px k → ℕ
u k a p = two ? p
unnamed : {A : Type 0} (k : ℕ) → Vec A k → ℕ
unnamed : {A : Type 0} (k : ℕ) → Vec A k → ℕ
unnamed k v = pick ?a ?b
unnamed k v = pick k (let h : Vec (?0 k v) (?1 k v) = v in h)
use crate::session::{Checked, Status, check_file};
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
