// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `hlevel L` proves `IsProp T` and `IsSet T` by the structure of `T` (spec §4.13), end to end.

use super::supposed_lines::{glued_with_lines, lines_and_text, normal_with_lines};
use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

axiom ℕ_set : IsSet ℕ
axiom List_set : {A : Type 0} → IsSet A → IsSet (List A)
axiom P : ℕ → Type 0
axiom P_prop : (n : ℕ) → IsProp (P n)
axiom Q : (n : ℕ) → P n → Type 0
axiom Q_prop : (n : ℕ) (p : P n) → IsProp (Q n p)
axiom pair_prop : {A B : Type 0} → IsProp A → IsProp B → IsProp (A × B)
record Coded (A : Type 0) : Type 0 where
  code : A → ℕ

axiom coded_set : {A : Type 0} → Coded A → IsSet A
axiom coded_list : {A : Type 0} → Coded A → Coded (List A)
axiom coded_pair : {A : Type 0} {B : A → Type 0} → Coded A → ((a : A) → Coded (B a)) → Coded ((a : A) × B a)
axiom prop_coded : {A : Type 0} → IsProp A → Coded A
axiom set_coded : {A : Type 0} → IsSet A → Coded A
axiom again : {A : Type 0} → (A → IsProp A) → IsProp A
axiom coded_nat : Coded ℕ
axiom twice : {A B C : Type 0} → (A → B → IsProp C) → IsProp (A → B → C)
axiom S : ℕ → Type 0
axiom S_prop : (n : ℕ) → IsProp (P n × P zero) → IsProp (S n)
axiom S_up : (n : ℕ) → IsProp (S (suc n)) → IsProp (S n)
axiom S_two : IsProp (S (suc (suc zero)))
axiom coded_by : {A : Type 0} (B : Type 0) → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom G : (ℕ → Type 0) → ℕ → Type 0
axiom there : (F : ℕ → Type 0) (n : ℕ) → IsProp (F (suc (suc n))) → IsProp (G F n)
axiom back : (n : ℕ) → IsProp (G S n) → IsProp (S (suc (suc n)))
axiom brings : (n : ℕ) → ((IsProp (S (suc (suc n))) → IsProp (P n)) → IsProp (P n)) → IsProp (S (suc n))
record At (n : ℕ) : Type 0 where
  at : P n

axiom by_a_path : (n : ℕ) → IsProp (Path ℕ (suc (suc n)) n) → At (suc n)
axiom to_a_path : (a b : ℕ) → At a → IsProp (Path ℕ a b)
record Far (n : ℕ) : Type 0 where
  far : S (suc (suc n))

axiom by_a_record : (n : ℕ) → IsProp (Far (suc n)) → IsProp (S (suc (suc n)))
axiom Lm : (ℕ → Type 0) → ℕ
axiom Ap : ℕ → ℕ → Type 0
axiom beta : (F : ℕ → Type 0) (n : ℕ) → IsProp (F n) → IsProp (Ap (Lm F) n)
axiom lends : (A : Type 0) → ((IsSet (List (List A)) → IsSet A) → IsSet A) → IsSet (List A)
axiom At2 : Type 0 → ℕ → Type 0

abbrev Lent : ℕ → Type 0 → Type 0
Lent zero A = IsProp (G S zero) → IsProp A
Lent (suc n) A = IsProp (At2 (List A) (suc n)) → IsProp A

axiom lends_by_cases : (n : ℕ) (A : Type 0) → (Lent n A → IsProp A) → IsProp (At2 A n)
axiom coded_again : (A B : Type 0) → Coded A → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
record Law (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) : Type 0 where
  law : ℕ

axiom by_a_law : (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) → Law A B to from back → Coded A
record Coded₂ (A B : Type 0) : Type 0 where
  both : A → B → ℕ

axiom by_both : (A B : Type 0) → Coded₂ B A → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom both_by : (A : Type 0) → Coded A → Coded₂ (ℕ × (ℕ × ℕ)) A
abbrev Next : ℕ → Type 0
Next zero = S (suc zero)
Next (suc n) = S (suc (suc n))

axiom by_the_next : (n : ℕ) → IsProp (Next n) → IsProp (S n)
abbrev Big : Type 0 → Type 0
Big A = Coded (List (List A))

axiom by_a_name : (A : Type 0) → Big A → Coded A
record Mark (A : Type 0) : Type 0 where
  mark : ℕ

axiom by_a_mark : (B : Type 0) → Mark B → (A : Type 0) → Coded B → Coded (List A)
axiom Mk : Type 0 → Type 0
axiom mk_nat : Mk ℕ
axiom mk_pair : (A B : Type 0) → Mk A → Mk B → Mk (A × B)
axiom step : (n : ℕ) → ((k : ℕ) → IsProp (S k)) → IsProp (S n)
axiom Both : (ℕ → ℕ) → (ℕ → ℕ) → Type 0
axiom both_alike : (b : ℕ → ℕ) → Both (λ x. b x) (λ y. b y)
axiom Up : Type 1 → Type 0
axiom Fr : Type 0 → Type 0
axiom mints : (B : Type 1) → (B → IsProp (Up B)) → IsProp (Fr (Up B))
axiom St {ℓ} : Type 0 → Type 0
axiom climbs {ℓ} : (A : Type 0) → St {ℓ + 1} A → St {ℓ} A

abbrev Keep : ℕ → ℕ → ℕ
Keep a b = a

axiom keeps : (n : ℕ) → At (Keep n (suc n)) → At n
axiom W : (A : Type 0) → (A → Type 0) → Type 0
axiom W_set : (A : Type 0) (B : A → Type 0) → IsSet A → ((a : A) → IsSet (B a)) → IsSet (W A B)
axiom Two : Type 0 → Type 0 → Type 0
axiom two : Two ℕ ℕ
axiom two_l : (A B : Type 0) → Two A B → Two (List A) B
axiom two_r : (A B : Type 0) → Two A B → Two A (List B)
axiom renews : (A : Type 0) (n : ℕ) → ((k : ℕ) → At2 A k) → At2 A n
axiom twin : (A B : Type 0) → Coded₂ A A → Two A B
axiom halves : (A : Type 0) → Two (List A) A → Coded₂ (List A) (List A)
axiom grows : {A : Type 0} → IsSet (List A) → IsSet A
axiom stays : {A : Type 0} → IsSet A → IsSet A

record R (n : ℕ) : Type 0 where
  p : P n
  q : Q n p
  all : (k : ℕ) → P k → P n × P k × Q n p

-- a proposition, though its first part is none
abbrev One : Type 0
One = (n : ℕ) × Path ℕ n zero
axiom One_prop : IsProp One
"#;

/// The status of `it : goal`, proved by `proof`; its first error's message and its notes; and the steps of its elaboration.
fn told(goal: &str, proof: &str) -> (Status, String, u64) {
    told_after("", goal, proof)
}

fn told_after(before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
    told_under("", before, goal, proof)
}

fn told_under(header: &str, before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
    let src = format!("{header}{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let said = d.errors.first().map(|e| e.message.to_string());
        let notes: String = d.notes.iter().map(|it| format!(" {}", it.1)).collect();
        let said = said.unwrap_or_default() + &notes;
        (d.status, said, d.steps.elaboration)
    })
}

#[test]
fn no_width_and_no_depth_is_too_much() {
    let wide = vec!["P n"; 40].join(" × ");
    let deep = (0..30).fold("P n".to_string(), |t, _| format!("(P n × {t})"));
    let row = "(k : ℕ) → ".repeat(30) + "P n";
    for ty in [&wide, &deep, &row] {
        for (says, list) in [
            ("IsProp", "P_prop"),
            ("IsProp", "(pair_prop, P_prop)"),
            ("IsSet", "P_prop"),
        ] {
            let goal = format!("(n : ℕ) → {says} ({ty})");
            let (status, said, _) = told(&goal, &format!("n = hlevel {list}"));
            assert_eq!(status, Status::Admitted, "{goal}: {said}");
        }
    }
}

#[test]
fn the_fragment() {
    for (goal, proof) in [
        ("(n : ℕ) → IsProp (R n)", "n = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsProp (R n)", "n x y = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsSet (R n)", "= hlevel (Q_prop, P_prop)"),
        (
            "IsSet ((n : ℕ) × (p : P n) × Q n p × (ℕ → List ℕ))",
            "= hlevel (List_set, ℕ_set, P_prop, Q_prop)",
        ),
        (
            "(n : ℕ) → IsProp (P n × One × P n)",
            "n = hlevel (P_prop, One_prop)",
        ),
        ("IsProp (¬ ℕ × ∥ ℕ ∥₁ × ⊥ × Unit {0})", "= hlevel"),
        (
            "(a b : ℕ × List ℕ × ℕ) → IsProp (Path (ℕ × List ℕ × ℕ) a b)",
            "a b = hlevel (ℕ_set, List_set)",
        ),
        (
            "(A : Type 0) → IsProp A → (a b : A) → IsSet (Path A a b)",
            "A h a b = hlevel",
        ),
        (
            "(A : Type 0) → Coded A → (a b : List A) → IsProp (Path (List A) a b)",
            "A c a b = hlevel (coded_set, List_set)",
        ),
        (
            "(A : Type 1) (B : A → Type 0) → IsProp A → ((a : A) → IsProp (B a)) → IsProp ((a : A) × B a × A)",
            "A B h k = hlevel",
        ),
        // (a premise on other terms that is at hand; a part that is evidence for a later one)
        (
            "IsProp (P zero × P zero) → IsProp (S zero)",
            "h = hlevel S_prop",
        ),
        ("IsProp (S (suc zero))", "= hlevel (S_up, S_two)"),
        ("(p : P zero) → P zero", "p = hlevel p"),
        ("Both (λ _. zero) (λ _. zero)", "= hlevel both_alike"),
        // (the statement written out, at a constructor)
        ("(x y : P zero) → Path (P zero) x y", "= hlevel P_prop"),
        (
            "(n : ℕ) → (x y : P (suc n)) → Path (P (suc n)) x y",
            "n = hlevel P_prop",
        ),
        ("(A : Type 0) → IsProp (IsProp A → A × A)", "A = hlevel"),
        ("ℕ → (ℕ → IsProp One) → IsProp One", "= hlevel"),
        ("(One → IsProp One) → IsProp One", "h = hlevel again"),
        // (a statement of a library's own, by its lemmas)
        (
            "(a b : List (ℕ × List ℕ)) → IsProp (Path (List (ℕ × List ℕ)) a b)",
            "a b = hlevel (coded_set, coded_list, coded_pair, coded_nat)",
        ),
        (
            "Coded (List ((n : ℕ) × (P n × P n × P n)))",
            "= hlevel (prop_coded, coded_list, coded_pair, coded_nat, P_prop)",
        ),
        (
            "(A : Type 0) → Coded A → IsSet (List A × List ℕ)",
            "A c = hlevel (coded_set, coded_list, coded_nat, c)",
        ),
        ("Mk (((ℕ × ℕ) × ℕ) × ℕ)", "= hlevel (mk_pair, mk_nat)"),
        (
            "(B : ℕ → Type 0) → ((n : ℕ) → IsSet (B n)) → IsSet (W ℕ (λ a. W ℕ (λ b. W ℕ (λ c. List (W ℕ B)))))",
            "B h = hlevel (W_set, List_set, ℕ_set)",
        ),
        (
            "Two (List (List (List ℕ))) (List (List (List (List ℕ))))",
            "= hlevel (two_r, two_l, two)",
        ),
        // (written out; and waiting for the goal)
        (
            "(n : ℕ) (x y : P n × P n × P n) → Path (P n × P n × P n) x y",
            "= hlevel P_prop",
        ),
        (
            "(n : ℕ) → ∥ ℕ ∥₁ → P n → P n × P n × P n",
            "n h p = ∥∥₁_rec (hlevel P_prop) (λ _. (p, p, p)) h",
        ),
    ] {
        let (status, said, _) = told(goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
}

/// A listed lemma that carries a statement along a retract takes a record to its fields as nested pairs.
#[test]
fn a_statement_of_a_librarys_own_at_any_width() {
    let list = "(coded_by, coded_pair, coded_list, coded_nat, prop_coded, P_prop, Q_prop)";
    let wide = ["ℕ"; 12].join(" × ");
    for ty in [&wide, "(n : ℕ) × List ℕ × P n × (ℕ × ℕ × ℕ)", "R zero"] {
        let (status, said, _) = told(&format!("Coded ({ty})"), &format!("= hlevel {list}"));
        assert_eq!(status, Status::Admitted, "{ty}: {said}");
    }
    let proof = "c = hlevel (coded_by, coded_pair, c)";
    let (status, said, _) = told("Coded ℕ → Coded (ℕ × ℕ × ℕ)", proof);
    assert_eq!(status, Status::Admitted, "{said}");
    let goal = "(h : (x : R zero) → Path (R zero) x x) → Law (R zero) (R zero) (λ x. x) (λ x. x) h → Coded (R zero)";
    let (status, said, _) = told(goal, "h l = hlevel (by_a_law, l)");
    assert_eq!(status, Status::Admitted, "{said}");
    let (_, said, _) = told("Coded (ℕ × S zero × ℕ)", &format!("= hlevel {list}"));
    assert!(said.contains("nothing proves `Coded (S 0)`"), "{said}");
}

const DATA: &str = r#"infixr 5 ◌⊎◌
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data Result (T E : Type 0) : Type 0 where
  err : E → Result T E
  ok : T → Result T E

axiom coded_unit : Coded (Unit {0})
axiom coded_sum : {A B : Type 0} → Coded A → Coded B → Coded (A ⊎ B)
axiom coded_result : {A B : Type 0} → Coded A → Coded B → Coded (Result A B)
axiom facts_coded : {A B : Type 0} → IsProp A → IsProp B → Coded (A × B)
axiom result_set : {A B : Type 0} → IsSet A → IsSet B → IsSet (Result A B)
axiom sum_set {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} → IsSet A → IsSet B → IsSet (A ⊎ B)
ruleset codes = (coded_unit, coded_nat, coded_list, coded_sum, coded_pair, coded_by, prop_coded, P_prop)

data Color : Type 0 where
  red green blue : Color

axiom coded_color : Coded Color

data Void : Type 0 where

data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A

data Dep (F : ℕ → Type 0) : Type 0 where
  some : (n : ℕ) → F n → P n → Dep F
  several : List Color → Dep F
  none : Dep F

data High {ℓ} (A : Type ℓ) : Type ℓ where
  low : High A
  high : A → ℕ → High A

data Bad : Type 0 where
  fine : ℕ → Bad
  fun : ℕ → (ℕ → ℕ) → Bad

data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]

data Is (n : ℕ) : ℕ → Type 0 where
  is : Is n n

record Basket : Type 0 where
  top : Wrap Color
  rest : List (Result Color Void)

abbrev found : Coded (Color × Wrap ℕ)
found = hlevel (codes, coded_color)
"#;

/// A data type with no recursion, index or path is a retract of the sum of its constructors' fields.
#[test]
fn a_plain_data_type_is_a_sum() {
    for (goal, proof) in [
        ("Coded Color", "= hlevel codes"),
        ("Coded Void", "= hlevel codes"),
        ("Coded Basket", "= hlevel codes"),
        ("Coded Basket", "= hlevel (coded_result, codes)"),
        ("Coded Basket", "= hlevel (result_set, codes)"),
        (
            "Coded Color",
            "= hlevel (coded_result, coded_unit, coded_by)",
        ),
        ("Coded (Dec (P zero))", "= hlevel codes"),
        (
            "(F : ℕ → Type 0) → ((n : ℕ) → Coded (F n)) → Coded (Dep F)",
            "F c = hlevel codes",
        ),
        ("IsSet Color", "= hlevel sum_set"),
        ("IsProp Void", "= hlevel"),
        ("(n : ℕ) → IsProp (Wrap (P n))", "n = hlevel P_prop"),
        (
            "(A : Type 1) → IsSet A → IsSet (High A)",
            "A s = hlevel (sum_set, ℕ_set)",
        ),
        (
            "(a b : Color) → IsProp (Path Color a b)",
            "a b = hlevel (coded_set, codes)",
        ),
        // (a listed lemma goes first)
        (
            "Path (Coded (Color × Wrap ℕ)) found (coded_pair coded_color (λ _. coded_by ℕ coded_nat (elim [ wrap n ↦ n ]) (λ n. wrap n) (elim [ wrap n ↦ λ _. wrap n ])))",
            "= λ _. found",
        ),
    ] {
        let (status, said, _) = told_after(DATA, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    let all = "(coded_result, result_set, sum_set, coded_set, codes)";
    for (goal, list, left) in [
        ("Coded Bad", "codes", "Coded (ℕ → ℕ)"),
        ("Coded Bad", "(facts_coded, codes)", "Coded (ℕ → ℕ)"),
        ("Coded (Wrap (List Bad))", all, "Coded (ℕ → ℕ)"),
        ("Coded (Result Bad ℕ ⊎ ℕ)", all, "Coded (ℕ → ℕ)"),
        ("Coded Circle", "codes", "Coded Circle"),
        ("Coded (Is zero zero)", "codes", "Coded (Is 0 0)"),
        ("Coded (List ℕ)", "(coded_by, coded_sum)", "Coded (List ℕ)"),
        ("Coded ⊥", "(coded_by, coded_sum)", "Coded ⊥"),
        ("IsProp Color", "codes", "IsProp Color"),
        ("IsSet Circle", "P_prop", "IsSet Circle"),
    ] {
        let (_, said, steps) = told_after(DATA, goal, &format!("= hlevel {list}"));
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert!(steps < 300_000, "{goal}: {steps}");
    }
    let wide: String = (0..200).map(|n| format!("  c{n} : ℕ → Wide\n")).collect();
    let before = format!("{DATA}\ndata Wide : Type 0 where\n{wide}");
    let (status, said, _) = told_after(&before, "Coded Wide", "= hlevel codes");
    assert_eq!(status, Status::Admitted, "{said}");
}

/// Lemmas whose premises grow have somewhere to go at each data type.
#[test]
fn the_try_by_cases_does_not_multiply() {
    let along = "(to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A";
    let before = format!(
        "{DATA}
axiom by_wraps : {{A : Type 0}} (B : Type 0) → Coded (Wrap (Wrap B)) → {along}
axiom by_twice : {{A : Type 0}} (B : Type 0) → Coded (B ⊎ B) → {along}
axiom wrapped : {{A : Type 0}} → Coded (Wrap (Wrap A)) → Coded A
axiom unwrapped : {{A : Type 0}} → Coded (Wrap A) → Coded A
axiom known : Coded (Wrap Bad)
ruleset many = (by_wraps, by_twice, coded_by, coded_sum, coded_unit, coded_nat, wrapped, unwrapped)
"
    );
    let (_, said, steps) = told_after(&before, "Coded (Wrap Bad)", "= hlevel many");
    assert!(said.contains("nothing proves"), "{said}");
    assert!(steps < 100_000, "{steps}");
    let proof = "= first_of (hlevel many, search known)";
    let (status, said, _) = told_after(&before, "Coded (Wrap Bad)", proof);
    assert_eq!(status, Status::Admitted, "{said}");
}

#[test]
fn a_refusal_names_what_is_left() {
    for (ty, left) in [
        ("P n × ℕ × P n", "`IsProp ℕ`"),
        ("(k : ℕ) → P k → S k", "`(x : ℕ) → IsProp (S x)`"),
        ("Path (List (S n)) nil nil", "`IsSet (S n)`"),
        ("(a : S n) → Path (S n) a a", "IsSet (S n)`"),
    ] {
        let goal = format!("(n : ℕ) → IsProp ({ty})");
        let (status, said, _) = told(&goal, "n = hlevel (P_prop, List_set)");
        assert_eq!(status, Status::Rejected, "{ty}");
        assert!(
            said.contains("nothing proves") && said.contains(left),
            "{said}"
        );
    }
}

const SETS: &str = r#"
data At' {A : Type 0} (a : A) : Type 0 where

data Ord : Type 0 where
  zero' : Ord
  limit : ℕ → (ℕ → ℕ → Ord) → Ord → Ord

data Tree {ℓ κ} (A : Type ℓ) (B : A → Type κ) : Type (ℓ ⊔ κ) where
  sup : (a : A) → (B a → Tree A B) → Tree A B

data Mixed : Type 0 where
  none : Mixed
  some : Mixed → (n : ℕ) → Mixed → S n → (S n → Mixed) → Mixed
  hidden : {n : ℕ} → At' n → Mixed

mutual
  data Small : Type 0 where
    small : Small
  data Large : Type 0 where
    large : Small → S zero → Large → Large
    other : ℕ → List ℕ → ℕ → Large
  data Empty : Type 0 where

data Up' (F : Type 0 → Type 0) (A : Type 0) : Type 0 where
  up : F (F A) → Up' F A → Up' F A

abbrev El : ℕ → Type 0
El zero = Ord
El (suc n) = List (El n)

Shut : Type 0
Shut = ℕ

data Vec : ℕ → Type 0 where
  vnil : Vec zero
"#;

/// A data type with no index and no path constructor is a set by its fields that do not recur.
#[test]
fn a_plain_data_type_is_a_set_by_its_fields() {
    for (goal, proof) in [
        (
            "IsSet ℕ × IsSet Ord × IsSet Small × IsSet Empty",
            "= (hlevel, hlevel, hlevel, hlevel)",
        ),
        (
            "(A : Type 1) (B : A → Type 0) → IsSet A → IsSet (Tree A B)",
            "A B h = hlevel",
        ),
        (
            "((n : ℕ) → IsSet (S n)) → IsSet (Mixed × Large)",
            "h = hlevel",
        ),
        (
            "(A : Type 0) → IsSet A → IsSet (Dec A) × IsSet (Prim.Derive.Or A ℕ)",
            "A h = (hlevel, hlevel)",
        ),
        (
            "IsSet (Up' List (Up' List ℕ)) × IsSet (El (suc (suc zero)))",
            "= (hlevel, hlevel)",
        ),
        (
            "(a b : List Ord) → IsProp (Path (List Ord) a b)",
            "a b = hlevel",
        ),
        // its statement: a premise for each constructor, of the sorts that are reached, that has a field which does not recur
        (
            "(A : Type 0) → IsSet A → IsSet (List A)",
            "= List.set_by_fields",
        ),
        (
            "IsSet ((n : ℕ) × S n) → IsSet ((n : ℕ) × At' n) → IsSet Mixed",
            "= Mixed.set_by_fields",
        ),
        (
            "IsSet (S zero) → IsSet (ℕ × List ℕ × ℕ) → IsSet Large",
            "= Large.set_by_fields",
        ),
        ("IsSet Small", "= Small.set_by_fields"),
        // a listed lemma goes first
        (
            "At' {A = IsSet (List ℕ)} (hlevel (List_set, ℕ_set)) → At' {A = IsSet (List ℕ)} (List_set ℕ_set)",
            "a = a",
        ),
    ] {
        let (status, said, _) = told_after(SETS, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    for (goal, left) in [
        ("IsSet Mixed", "(x : ℕ) → IsSet (S x)"),
        ("IsSet (List Shut)", "IsSet Shut"),
        ("IsSet (Vec zero)", "IsSet (Vec 0)"),
        ("IsSet (Up' List (S zero))", "IsSet (S 0)"),
        ("IsProp Ord", "IsProp Ord"),
    ] {
        let (_, said, steps) = told_after(SETS, goal, "= hlevel");
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert_eq!(
            said.contains("has an index"),
            goal.contains("Vec"),
            "{said}"
        );
        assert!(steps < 20_000, "{goal}: {steps}");
    }
}

/// Equality of such a type is decided by its fields, if no recursive field is a function; and the decision computes.
#[test]
fn equality_is_decided_by_the_fields() {
    let more = format!(
        "{SETS}\nrecord Pt : Type 0 where\n  x : ℕ\n  y : List ℕ\n  z : Small\n\n\
         data Three : Type 0 where\n  three : ℕ → Pt → Unit {{0}} → Three → Three\n  stop : Three\n\n\
         abbrev dec : Discrete Three\ndec = hlevel\n\nabbrev says : {{A : Type 0}} → Dec A → ℕ\nsays = elim [ yes _ ↦ suc zero | no _ ↦ zero ]\n\n\
         abbrev at : ℕ → Three\nat n = three zero (record {{ x = n; y = cons n nil; z = small }}) tt stop\n\n\
         axiom hedberg : {{A : Type 0}} → Discrete A → IsSet A\naxiom set_dec : {{A : Type 0}} → IsSet A → Discrete A\n\
         axiom list_dec : {{A : Type 0}} → Discrete A → Discrete (List A)\n"
    );
    for (goal, proof) in [
        ("Id ℕ (says (dec (at zero) (at zero))) (suc zero)", "= refl"),
        ("Id ℕ (says (dec (at zero) (at (suc zero)))) zero", "= refl"),
        (
            "(A : Type 0) → Discrete A → Discrete (List (A × ℕ × A))",
            "A d = hlevel",
        ),
        (
            "Discrete (S zero) → Discrete (List (List (S zero)))",
            "d = hlevel list_dec",
        ),
        (
            "((x y : S zero) → Dec (Path (S zero) y x)) → Discrete (S zero)",
            "flip = hlevel",
        ),
        (
            "Discrete (S zero) → IsSet (List (S zero))",
            "d = hlevel hedberg",
        ),
        (
            "IsSet (S zero) → Discrete (S zero × ℕ)",
            "s = hlevel (hedberg, set_dec)",
        ),
        ("(a b : Pt) → Dec (Path Pt a b)", "a b = hlevel"),
        ("(a b : Pt) → Dec (Path Pt a b)", "a = hlevel"),
        ("(n : ℕ) → Dec (Path Three (at n) stop)", "n = hlevel"),
        (
            "Discrete (S zero) → Discrete (ℕ × List ℕ × ℕ) → Discrete Large",
            "= Large.discrete_by_fields",
        ),
    ] {
        let (status, said, _) = told_after(&more, goal, proof);
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
    }
    for (goal, proof, words) in [
        ("Discrete Ord", "= hlevel", "nothing proves `Discrete Ord`"),
        (
            "(a b : Ord) → Dec (Path Ord a b)",
            "a b = hlevel",
            "nothing proves `(x : Ord) → (y : Ord) → Dec",
        ),
        ("Dec (S zero)", "= hlevel", "The goal is `Dec (S 0)`"),
        (
            "Discrete Large",
            "= hlevel",
            "nothing proves `Discrete (S 0)`",
        ),
        (
            "Discrete (S zero)",
            "= hlevel (hedberg, set_dec)",
            "nothing proves",
        ),
        (
            "IsSet (S zero)",
            "= hlevel (set_dec, hedberg)",
            "nothing proves",
