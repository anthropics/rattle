// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 13 on the model, from antt's own surface text: the section's worked example, the examples of its notes, and
//! the texts by which the stand-in for this section was shown to flip.
//!
//! Each function is compiled by the whole crate with [`Model::states`] and [`Model::tests_leaves`] set. So at each leaf the
//! clause is checked twice: over the leaf itself (20.7), and, walked from its text, over a Λ of its own, which is then held
//! to the leaf (13.8). Once the function is compiled the reader asks each question of the compiled term
//! (`Program::leaves`, `Program::confirmed`); a question that fails is an `Err`. What a check could not make is in
//! `Model::silent`, and refuses nothing.

use std::rc::Rc;

use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::rec;
use crate::sem::Check;
use crate::text::Function;
use crate::tree::compile;
use crate::why::Ended;

/// Reads a text into the program, every clause stated. `Err` has the refusal's variant, or what the reader could
/// not read.
fn read(p: &mut Program, text: &str) -> Result<(), String> {
    (p.m.states, p.m.tests_leaves) = (true, true);
    let serve: Serve = Rc::new(rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        compile(m, f).map_err(|ended| match ended {
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Stopped(_) => "stopped".to_owned(),
        })
    };
    let read = p.read(text, &serve, &mut compile);
    match (read, p.m.said_outside.take(), p.m.refused_call.take()) {
        (Err(_), _, Some(call)) => Err(format!("a call: {}", call.into_parts().0.name())),
        (Err(_), Some(said), None) => Err(format!("a body: {said}")),
        (read, _, _) => read,
    }
}

const DECLARATIONS: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊤ : Type 0 where
  tt : ⊤
data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
data E : ℕ → ℕ → Type 0 where
  c : (m : ℕ) → E m m
";

/// The declarations, then `text`; what was said, and for each clause: its function, its number, whether its question
/// holds, and the length of its Λ.
fn stated(text: &str) -> (Result<(), String>, Vec<(String, u32, bool, usize)>) {
    let mut p = Program::new();
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    let said = read(&mut p, text);
    assert!(p.m.silent.is_empty(), "{:?}", p.m.silent);
    (said, p.confirmed)
}

/// Every clause of `text` is stated and holds; the lengths of the Λs, clause by clause.
fn lengths(text: &str) -> Vec<usize> {
    let (said, confirmed) = stated(text);
    assert_eq!(said, Ok(()));
    assert!(confirmed.iter().all(|c| c.2), "{confirmed:?}");
    confirmed.iter().map(|c| c.3).collect()
}

#[test]
fn a_function_with_no_index_is_stated_clause_by_clause() {
    // x₀ ; and x₀ n: the field is appended, and nothing stands after x₀ to be copied.
    let text = "
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
";
    assert_eq!(lengths(text), [1, 2]);
}

#[test]
fn a_later_column_gets_a_copy_at_the_constructor() {
    // 13.3, "Without it R1 fails": `f (suc n) v` at `(x : ℕ) → Vec ℕ x → ℕ`: x₀ v₀ n v₁, v₁ : Vec ℕ (suc n).
    let text = "
f : (x : ℕ) → Vec ℕ x → ℕ
f zero v = zero
f (suc n) v = n
";
    assert_eq!(lengths(text), [3, 4]);
}

#[test]
fn the_sections_worked_example() {
    // Λ = x₀ b₀ e₀ y₀ b₁ e₁ n b₂ e₂ m₀ e₃ m₁.
    let text = "
k : (x b : ℕ) → E b x → ℕ
k zero b e = zero
k (suc zero) b e = zero
k (suc (suc n)) b (c m) = m
";
    assert_eq!(lengths(text)[2], 12);
}

#[test]
fn a_binder_before_the_scrutinee_is_solved() {
    // The notes' example 1: Λ = A n₀ b₀ v₀ m a₀ t₀ b₁ v₁ a₁ t₁.
    let text = "
keep : (A : Type 0) (n : ℕ) (b : Fin n) → Vec A n → Fin n
keep A n b nil = b
keep A n b (cons m a t) = b
";
    assert_eq!(lengths(text)[1], 11);
}

#[test]
fn a_recursive_function_is_stated_with_its_calls_opaque() {
    let text = "
plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
";
    assert_eq!(lengths(text), [3, 4]);
}

const MORE: &str = "
data D : ℕ → Type 0 where
  d : (k : ℕ) → D (suc k)
data D2 : ℕ → ℕ → Type 0 where
  d0 : (m : ℕ) → D2 m m
  d1 : (m k : ℕ) → D2 m k → D2 m k
data E2 : ℕ × ℕ → Type 0 where
  c2 : (m : ℕ) → E2 (zero , m)
data E3 : ℕ → ℕ → ℕ → Type 0 where
  c3 : (m : ℕ) → E3 m m m
data Le : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → Le zero n
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)
data Bool : Type 0 where
  true : Bool
  false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
cz : ℕ → ℕ
cz n = zero
kk : ℕ → ℕ → ℕ
kk a n = a
pr : ℕ → ℕ
pr zero = zero
pr (suc n) = n
";

/// The declarations and [`MORE`], then `text`, which is admitted with every question confirmed. The program, with what was
/// noted of `text` alone.
fn with_more(text: &str) -> Program {
    let mut p = Program::new();
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    read(&mut p, MORE).expect("more declarations are read");
    p.confirmed.clear();
    p.leaves.clear();
    p.m.silent.clear();
    // (the model asks a question by putting the whole compiled value for the opaque variable: dear at a long Λ)
    p.m.fuel = 2_000_000_000;
    assert_eq!(read(&mut p, text), Ok(()), "{text}");
    p
}

/// No check is silent of `text`. For each clause that the oracle states: its number, and the length of its Λ.
fn held(text: &str) -> Vec<(u32, usize)> {
    let p = with_more(text);
    assert!(p.m.silent.is_empty(), "{text}: {:?}", p.m.silent);
    // 20.7's test is made of the same clauses.
    let at_the_leaves: Vec<u32> = p.leaves.iter().map(|c| c.1).collect();
    let stated: Vec<u32> = p.confirmed.iter().map(|c| c.1).collect();
    assert_eq!(at_the_leaves, stated, "{text}");
    p.confirmed.iter().map(|c| (c.1, c.3)).collect()
}

/// Of which clauses of `text` the oracle is silent, and why; 20.7's test is silent of none, and holds of every clause.
fn silent(text: &str) -> Vec<(u32, String)> {
    let p = with_more(text);
    assert!(p.m.silent.iter().all(|s| s.0 == Check::TheClause));
    assert!(!p.leaves.is_empty() && p.leaves.iter().all(|c| c.2));
    (p.m.silent.iter()).map(|s| (s.1.0, s.2.clone())).collect()
}

#[test]
fn a_solution_that_spells_its_own_variable_needs_no_witness() {
    // The notes' example 2: Λ = f g n₀ x₀ m₀ x₁ m₁, σ : n , m ↦ g (f n₀). The unit type has η.
    let text = "
t1 : (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ
t1 f g n (c m) = m
";
    assert_eq!(held(text), [(0, 7)]);
}

/// Law 1 of a DECLARATION. The stand-in for this section asked of a normal form whether it MENTIONS a variable: it
/// refused the first of each pair ("an index equation is cyclic") and admitted the second, though the types convert.
#[test]
fn a_verdict_does_not_hang_on_how_an_index_is_spelled() {
    let pairs = [
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g u) → ℕ",
            "t1 u f g n (c m) = m",
        ),
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g (f n)) n → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g u) n → ℕ",
            "t1 u f g n (c m) = m",
        ),
        (
            "(n : ℕ) → E n (cz n) → ℕ",
            "(n : ℕ) → E n zero → ℕ",
            "t1 n (c m) = m",
        ),
        (
            "(b : ℕ) (n : ℕ) → E n (kk b n) → ℕ",
            "(b : ℕ) (n : ℕ) → E n b → ℕ",
            "t1 b n (c m) = m",
        ),
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g (f k)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g u) → ℕ",
            "t1 u f g n k (c3 m) = m",
        ),
    ];
    for (spelled, plain, clause) in pairs {
        let spelled = held(&format!("t1 : {spelled}\n{clause}\n"));
        let plain = held(&format!("t1 : {plain}\n{clause}\n"));
        // One path, and so one shape of Λ (13, "Stability").
        assert_eq!(spelled, plain, "{clause}");
    }
}

#[test]
fn the_walk_goes_in_the_trees_order() {
    // 13.3, "Why the tree's order": `suc k ≃ pr n` has no step until the later pattern gives `n ≔ suc j`; the tree
    // splits the vector first, because the first clause holds a variable at column 2.
    let text = "
l : (n : ℕ) → D (pr n) → Vec ℕ n → ℕ
l n x nil = zero
l n (d k) (cons j y zs) = k
";
    assert_eq!(held(text).len(), 2);
}

#[test]
fn at_a_reach_the_statement_passes_a_crossing_where_the_side_hangs_on_the_later_entry() {
    // 13's Open 2, as it stood until 6.3 had its third left-out. The tree: `n° ≔ m`, then Field with the copies left out. The
    // walk: `m ≔ n₀`; then `n₀ ≃ suc z₀` has Binder at n₀, and z₀ stands after it: a crossing. `suc z₀` hangs on z₀ at every
    // instance, so z₀ is left alone, and the oracle speaks.
    let text = "
f : (n z : ℕ) → D2 n (suc z) → ℕ
f n z (d0 m) = m
f n z (d1 m k t) = f n z t
";
    assert_eq!(silent(text), []);
    assert_eq!(held(text).len(), 2);
    // So it does with z declared before n.
    let text = "
f : (z n : ℕ) → D2 n (suc z) → ℕ
f z n (d0 m) = m
f z n (d1 m k t) = f z n t
";
    assert_eq!(held(text).len(), 2);
}

#[test]
fn a_second_text_at_which_the_statement_passes_a_crossing_at_a_reach() {
    // The harness's R.21.2.32, the remedy. The tree: `n° ≔ suc m`, then Field, `m ≔ suc k°`, with Σ° left out. The walk:
    // `n ≔ suc m₀` leaves its block m₀ out, and the copies k₁ x₁ v₁ stand after m₀; then `m₀ ≃ suc k₁` is Field's case 2, and
    // `suc k₁` does not live before m₀ (21.2.34's shape). It hangs on k₁ at every instance: Field leaves k₁ alone (7.5).
    let declarations = "
data D3 : ℕ → ℕ → Type 0 where
  e0 : (m : ℕ) → D3 (suc m) m
  e1 : (m j : ℕ) → D3 m (suc j) → D3 (suc m) (suc j)
tl : (m : ℕ) → Vec ℕ (suc m) → Vec ℕ m
tl m (cons n a t) = t
";
    let text = "
f : (n k : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f n k (e0 m) v = zero
f n k (e1 m j r) v = f m j r (tl m v)
";
    assert_eq!(silent(&format!("{declarations}{text}")), []);
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
    // With k declared before n it is not copied, and Field passes as it always did.
    let text = "
f : (k n : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f k n (e0 m) v = zero
f k n (e1 m j r) v = f j m r (tl m v)
";
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
}

#[test]
fn records_and_tuples() {
    // A variable at a record type is solved whole: Binder at p.
    assert_eq!(
        held("r1 : (p : ℕ × ℕ) → E2 p → ℕ\nr1 p (c2 m) = m\n"),
        [(0, 4)]
    );
    // An opening in the equations (13.4, 6): Binder at the component `p.0`.
    assert_eq!(
        held("r2 : (p : ℕ × ℕ) → D (p.0) → ℕ\nr2 p (d k) = k\n"),
        [(0, 9)]
    );
    // 13.3, 4: p₀ a b.
    assert_eq!(held("sw : ℕ × ℕ → ℕ\nsw (a , b) = b\n"), [(0, 3)]);
    let nested = "
sw : ℕ × ℕ → ℕ
sw (zero , b) = b
sw (suc a , b) = a
";
    assert_eq!(held(nested), [(0, 4), (1, 5)]);
}

#[test]
fn dimensions_are_binders_that_are_never_solved() {
    // The notes' example 4: Λ = x₀ , i. The faces are no part of the statement.
    let circle = "
id : S¹ → S¹
id base = base
id (loop i) = loop i
";
    assert_eq!(held(circle), [(0, 1), (1, 2)]);
    // A dimension argument is a column.
    let column = "
pf : Bool → (i : 𝕀) → ℕ
pf true i = zero
pf false i = suc zero
";
    assert_eq!(held(column), [(0, 3), (1, 3)]);
}

#[test]
fn the_dimensions_of_the_declared_types_own_extension_type_are_columns() {
    // 14.1 (b): the clauses write a pattern for i. Λ = b₀ i i' (the later column gets its copy); the faces are no part of
    // the statement; the left side applies the function to i by the extension type's own application.
    let text = "
pth : Bool → (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
pth true i = zero
pth false i = zero
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
    // Into a higher inductive type, with a split beneath the cube's column.
    let text = "
sq : (b : Bool) → (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
sq true i = loop i
sq false i = base
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
}

#[test]
fn at_a_pretype_goal_both_sides_are_applied() {
    // 13.7: `Id` cannot be formed at `(i : 𝕀) → ℕ`. Λᵍ = i; asked: `pf true i ≡ (λ i. zero) i : ℕ`.
    let text = "
pf : Bool → (i : 𝕀) → ℕ
pf true = λ i. zero
pf false = λ i. suc zero
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
}

#[test]
fn an_absurd_clause_is_walked_and_states_nothing() {
    let text = "
lookup : (A : Type 0) (n : ℕ) → Vec A n → Fin n → A
lookup A n nil i = elim i [ ]
lookup A n (cons m x xs) (fz k) = x
lookup A n (cons m x xs) (fs k i) = lookup A m xs i
";
    let clauses: Vec<u32> = held(text).iter().map(|c| c.0).collect();
    assert_eq!(clauses, [1, 2]);
}

#[test]
fn beneath_a_reach_the_bridge_holds() {
    // 13.3, "At a node with a reach they part"; δ̂ is the bridge (13.8), and its conversions are asked at each leaf.
    let zip = "
zip : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (A × B) n
zip A B n nil nil = nil
zip A B n (cons m a t) (cons k b u) = cons m (a , b) (zip A B m t u)
";
    assert_eq!(held(zip).len(), 2);
    let le_trans = "
le-trans : (a b e : ℕ) → Le a b → Le b e → Le a e
le-trans a b e (z≤ n) q = z≤ e
le-trans a b e (s≤ m n p) (s≤ m₂ n₂ r) = s≤ m n₂ (le-trans m n n₂ p r)
";
    assert_eq!(held(le_trans).len(), 2);
}

#[test]
fn met_from_right_to_left_lambda_doubles() {
    // 13.4, "What copying by position costs": k columns give 2^(k+1) − 2 binders.
    let three = "
f : ℕ → ℕ → ℕ → ℕ
f a b zero = zero
f a zero (suc x) = zero
f zero (suc b) (suc x) = zero
f (suc a) (suc b) (suc x) = zero
";
    assert_eq!(held(three).last(), Some(&(3, 14)));
    let four = "
f : ℕ → ℕ → ℕ → ℕ → ℕ
f a b x zero = zero
f a b zero (suc y) = zero
f a zero (suc x) (suc y) = zero
f zero (suc b) (suc x) (suc y) = zero
f (suc a) (suc b) (suc x) (suc y) = zero
";
    assert_eq!(held(four).last(), Some(&(4, 30)));
}

#[test]
fn a_walk_whose_lambda_grows_too_long_is_given_up() {
    // Ten columns would give 2,046 binders. The oracle says nothing of such a clause; the text is admitted, and 20.7's test,
    // which has no Λ, confirms every clause.
    let k = 10;
    let names: Vec<String> = (0..k).map(|i| format!("x{i}")).collect();
    let mut text = format!("f : {}ℕ\n", "ℕ → ".repeat(k));
    for zero_at in (0..k).rev() {
        let row: Vec<String> = (0..k)
            .map(|i| match i.cmp(&zero_at) {
                std::cmp::Ordering::Less => names[i].clone(),
                std::cmp::Ordering::Equal => "zero".to_owned(),
                std::cmp::Ordering::Greater => format!("(suc {})", names[i]),
            })
            .collect();
        text.push_str(&format!("f {} = zero\n", row.join(" ")));
    }
    let all: Vec<String> = names.iter().map(|n| format!("(suc {n})")).collect();
    text.push_str(&format!("f {} = zero\n", all.join(" ")));
    let said = silent(&text);
    assert!(
