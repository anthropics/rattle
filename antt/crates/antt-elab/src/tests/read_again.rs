































                "{}",
                goal.context_text()
                goal.context_text().ends_with(&format!("h : {shown}")),
            "(l : List ℕ) (p : ℕ × ℕ) (t : Tag (suc zero))",
            "(n : ℕ)",
            "(n : ℕ)",
            "(v : Vec ℕ zero)",
            "(xs : List ℕ)",
            "(xs : List ℕ)",
            "length {A = ℕ} (append none none) ≋ n",
            "length {A = ℕ} (append none none) ≋ n",
            "map (λ x. x) xs ≋ xs",
            "map (λ x. x) xs ≋ xs",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
            "map {B = ℕ × ℕ} (λ x. (x, x)) xs ≋ []",
            "Of (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
            "Of {n = suc zero} (ap (second [] l p) (λ q. elim (first q) as (λ x. ℕ) [ zero ↦ q.1 | suc j ↦ j ]) t)",
            "Same none xs",
            "Same none xs",
            "vcons 0 v ≋ vcons 0 vnil",
            "vcons zero v ≋ vcons zero vnil",
            "{PRE}\nf : {{n : ℕ}} (m : ℕ) → length {{A = T n}} (none {{A = ℕ}}) ≋ m\n{clause}\n"
            "◌≋◌ {A = List ℕ} [] []",
            "◌≋◌ {A = List ℕ} [] []",
            "⦃e : Eq (List ℕ)⦄ (xs : List ℕ)",
            );
            .collect();
            .map(|it| &shown[it.span.start as usize..it.span.end as usize])
            .message
            .to_string();
            assert!(
            assert_eq!(f.status, Status::Admitted, "{shown}: {:?}", f.errors);
            assert_eq!(goal.goal.as_ref().expect("a type").glued, shown);
            assert_eq!(hover.instantiated.unwrap_or(hover.declared), shown);
            assert_eq!(shown, "length (none {A = ℕ}) ≋ m");
            format!("{PRE}\nmod _ {binders} where\n  f : {h} → {ty}\n  f h = {body}\n")
            let analysis = crate::ide::analyze_path(super::scratch_path(), &text, stack, None);
            let back = check_file(&pasted, stack);
            let checked = check_file(&holed, stack);
            let checked = check_file(&text, stack);
            let f = back.decls.last().expect("f");
            let goal = &checked.decls.last().expect("f").goals[0];
            let goal = &checked.decls.last().expect("f").goals[0];
            let hover = analysis.hover(text.rfind(at).expect("a use") as u32);
            let hover = hover.expect("a hover");
            let shown = &goal.goal.as_ref().expect("a type").glued;
            text("ℕ", &format!("let it : {shown} → ℕ = λ _. zero in any")),
            text(&format!("({ty})"), "?"),
         f = let F : ℕ → Type 0 = unfold S in (λ n. S n) in let g : (v : F zero) → K F {n = zero} v = λ v. ?h in zero\n",
        "f {n = _} m = ?h",
        "f {n} m = elim n [ zero ↦ ?h | suc k ↦ any ]",
        "K : {n : ℕ} → T n → Type 0\nK x = ℕ\n\nf : (n m : ℕ) → {x : T n} → K {n = n} x\nf zero zero = any\nf n m = ?h\n",
        "K : {{n : ℕ}} → T n → Type 0\nK x = ℕ\n\nf : T zero → ℕ\nf x = let a : {ty} = ?a in let b : {ty} = ?b in zero\n"
        "S : ℕ → Type 0\nS n = ℕ\n\nK : (F : ℕ → Type 0) → {n : ℕ} → F n → Type 0\nK F x = ℕ\n\nf : ℕ\n\
        (
        (
        (
        (
        (
        (
        (
        ("(p : 𝕀 → List ℕ) (i : 𝕀)", "none ≋ p i", "none ≋ p i"),
        ("(xs : List ℕ)", "none ≋ xs", "none ≋ xs"),
        (above_the_line, "h none", "K {n = 0} v"),
        (several_cases, "h any", "P (none {A = ℕ}) → ℕ"),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        // all that are left out are found
        // beside a look-up, and under a dimension
        // of those that are one blank, the outermost
        // one that the rule leaves out: the `elim` waits until its type has computed
        // rather the one that is the blank than the operator's, which holds it
        assert!(checked.all_caught().is_empty());
        assert!(said.contains("none {A = ℕ} ≋ xs"), "{said}");
        assert_eq!(hover.instantiated.as_deref(), Some(shown));
        assert_eq!(names, ["map", "xs", "≋", "none", "map", "xs", "≋", "none"]);
        f : (n m : ℕ) (h : P {A = T n} (none {A = ℕ}) → ℕ) → ℕ\nf zero zero h = zero\nf n m h = h any\n";
        f : unfold F in ((v : F zero) → (h : K {n = zero} v) → cons h none ≋ none)\nunfolding O\nf = any\n";
        f.goals.iter().map(|g| g.goal_text()).collect()
        let (holed, pasted) = (
        let analysis = crate::ide::analyze_path(super::scratch_path(), &text, stack, None);
        let checked = check_file(&text, stack);
        let checked = check_file(&text, stack);
        let f = checked.decls.last().expect("f");
        let hover = analysis.hover(text.rfind("box").expect("a use") as u32);
        let hover = hover.expect("a hover");
        let names = hover.instantiated_names.iter();
        let names: Vec<&str> = names
        let said = checked.decls.last().expect("f").errors[0]
        let shown = "map (λ x. x) xs ≋ none → map (λ x. x) xs ≋ none";
        let text = format!(
        let text = format!("{PRE}\n{text}");
        let text = |h: &str, body: &str| {
        super::with_large_stack(move |stack| {
        super::with_large_stack(move |stack| {
        super::with_large_stack(move |stack| {
        });
        });
        });
        };
    ));
    );
    );
    ] {
    ] {
    ];
    assert!(shown.iter().all(|it| it.starts_with(written)), "{shown:?}");
    assert!(shown[0].starts_with("K F v  "), "{shown:?}");
    assert_eq!(shown, ["length (none {A = ℕ}) ≋ 0"]);
    assert_eq!(shown.len(), 2, "{shown:?}");
    for (binders, ty, shown) in cases {
    for (text, at, shown) in [
    for clause in [
    let above_the_line = "F : ℕ → Type 0\nF n = ℕ\n\nO : ℕ\nO = zero\n\nK : {n : ℕ} → F n → Type 0\nK x = ℕ\n\n\
    let cases = [
    let several_cases = "P : {A : Type 0} → List A → Type 0\nP xs = ℕ\n\n\
    let shown = goals(
    let shown = goals(
    let shown = goals("f : {n : ℕ} → length {A = T n} (none {A = ℕ}) ≋ zero\nf = ?h\n");
    let shown = goals(&format!(
    let text = format!("{PRE}\nf : (xs : List ℕ) → map (λ x. x) xs ≋ none\nf xs = box any\n");
    let text = format!("{PRE}\nf : (xs : List ℕ) → none ≋ xs\nf xs = xs\n");
    let text = format!("{PRE}\n{text}");
    let ty = "K {n = zero} x × ((y : T zero) → K {n = zero} y)";
    let written = "K {n = 0} x × ((y : T 0) → K {n = 0} y)  ";
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    use antt_ide::Analysis;
    use antt_ide::Analysis;
    }
    }
    }
    })
    });
    });
  [] : List A
  cons : A → List A → List A
  same : A → A → Type 0
  suc : ℕ → ℕ
  tag : Tag n
  two : A → B → Two A B
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  zero : ℕ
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The types of goals and hovers are printed with the implicit arguments that a reading of the print does not find (`elab/read_again.rs`).
/// Each type is shown as the goal and as a line of the context, and its print is admitted as the type of a `let`.
/// The texts of the goals of `f`, which stands in `text`. Nothing may have been caught.
abbrev T : ℕ → Type 0
abbrev Tup : ℕ → Type 0
ap : {B D : Type 0} → B → (B → ℕ) → D → Two B D
ap b f d = two b d
append : {A : Type 0} → List A → List A → List A
append xs ys = ys
axiom any : {A : Type 0} → A
box : {A : Type 0} → A → A
box a = a
const PRE: &str = "\
data List (A : Type 0) : Type 0 where
data Tag (n : ℕ) : Type 0 where
data Two (A B : Type 0) : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
first : ℕ × ℕ → ℕ
first p = p.0
fn a_form_that_the_rule_prints_alike_is_not_shown() {
fn a_hover_is_read_back_too() {
fn a_hover_keeps_the_rule_where_a_reading_would_mislead() {
fn a_let_over_the_constant_of_a_form_is_read() {
fn a_refusal_goes_by_the_rule() {
fn an_argument_is_written_only_if_the_reading_does_not_find_it() {
fn goals(text: &str) -> Vec<String> {
fn no_argument_is_put_back_that_names_what_the_hole_cannot_use() {
fn the_cases_of_a_catch_all_keep_their_goals() {
fn what_is_settled_at_one_hole_serves_a_deeper_one() {
infix 4 ◌≋◌
length : {A : Type 0} → List A → ℕ
length xs = zero
map : {A B : Type 0} → (A → B) → List A → List B
map f xs = []
none : {A : Type 0} → List A
none = []
Of : {n : ℕ} → Two (Tup n) (Tag n) → Type 0
Of x = ℕ
record Eq (A : Type 0) : Type 1 where
Same : {A : Type 0} ⦃e : Eq A⦄ → A → A → Type 0
Same ⦃e⦄ x y = e.same x y
second : {A B : Type 0} → A → A → B → B
second a b c = c
T n = ℕ
Tup (suc n) = ℕ × ℕ
Tup zero = ℕ
use crate::session::{Status, check_file};
x ≋ y = ℕ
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
◌≋◌ : {A : Type 0} → A → A → Type 0
