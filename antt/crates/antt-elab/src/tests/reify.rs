// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `reify L` finds the expressions for a proof by reflection (spec §4.13), end to end.

use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

abbrev nth : {A : Type 0} → A → List A → ℕ → A
nth d nil i = d
nth d (cons x xs) zero = x
nth d (cons x xs) (suc i) = nth d xs i

record Ring : Type 1 where
  C : Type 0
  lit : ℕ → C
  add : C → C → C
  neg : C → C

data E : Type 0 where
  con : ℕ → E
  add : E → E → E
  sub : E → E → E
  twice : E → E
  same : E → E
  neg : E → E
  var : ℕ → E

abbrev run : (R : Ring) → List R.C → E → R.C
run R env (con n) = R.lit n
run R env (add a b) = R.add (run R env a) (run R env b)
run R env (sub a b) = R.add (run R env a) (R.neg (run R env b))
run R env (twice a) = R.add (run R env a) (run R env a)
run R env (same a) = run R env a
run R env (neg a) = R.neg (run R env a)
run R env (var i) = nth (R.lit 0) env i

abbrev One : (R : Ring) → R.C → Type 0
One R t = (vs : List R.C) × (e : E) × Path R.C (run R vs e) t

axiom plus : ℕ → ℕ → ℕ
axiom minus : ℕ → ℕ

abbrev nat : Ring
nat = record { C = ℕ; lit = λ n. n; add = plus; neg = minus }

abbrev alike : Ring
alike = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. x }

axiom any : {A : Type 0} → A → A → A
axiom swap : ℕ × ℕ → ℕ

abbrev functions : Ring
functions = record { C = ℕ → ℕ; lit = λ n m. n; add = any; neg = any (λ m. m) }

abbrev doubled : Ring
doubled = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. swap (x, 0) }

abbrev last : ℕ → List ℕ → E → ℕ
last d env e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ nth d env i ]

abbrev of_numbers : List ℕ → E → List ℕ
of_numbers env e = elim e as (λ _. List ℕ) [ con n ↦ nil | add (_ → a) _ ↦ a | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ a | var i ↦ elim (nth 0 env i) as (λ _. List ℕ) [ zero ↦ nil | suc _ ↦ nil ] ]

axiom Le : ℕ → ℕ → Type 0

data S : Type 0 where
  le : E → E → S
  both : S → S → S
  given : S → S → S

abbrev says : List ℕ → S → Type 0
says env (le a b) = Le (run nat env a) (run nat env b)
says env (both p q) = says env p × says env q
says env (given p q) = says env p → says env q

abbrev Said : Type 0 → Type 1
Said G = (vs : List ℕ) × (s : S) × Path (Type 0) (says vs s) G

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev deeper : ℕ → List ℕ → E → ℕ
deeper d env (con n) = n
deeper d env (add a b) = plus (deeper (suc d) env a) (deeper d env b)
deeper d env (sub a b) = 0
deeper d env (twice a) = 0
deeper d env (same a) = 0
deeper d env (neg a) = plus d (minus (deeper d env a))
deeper d env (var i) = nth 0 env i

data Box : Type 0 where
  box : List ℕ → Box

data Two : Type 0 where
  one two : Two
  under : Two → Two

axiom on_functions : (ℕ → ℕ → ℕ) → ℕ
axiom on_pairs : (ℕ × ℕ) × ℕ → ℕ
axiom everywhere : (ℕ → ℕ) → ℕ

abbrev closed : (ℕ × ℕ) × ℕ → Two → ℕ
closed p one = on_functions plus
closed p two = on_pairs p
closed p (under a) = everywhere (λ n. plus n (closed p a))

data K {ℓ} : Type 0 where

abbrev at_levels : Two → Type 0
at_levels one = K {0}
at_levels two = K {1}
at_levels (under a) = at_levels a

abbrev on_a_line : ((𝕀 → ℕ) → ℕ) → {n : ℕ} → Path ℕ n n → 𝕀 → Two → ℕ
on_a_line along p i one = p i
on_a_line along p i two = 0
on_a_line along p i (under a) = along (λ j. plus (p j) (on_a_line along p i a))

record Top : Type 0 where

axiom to_top : E → Top
axiom of_top : Top → ℕ

data Tree : Type 0 where
  leaf : Tree
  node : ℕ → (ℕ → Tree) → Tree

abbrev at_the_root : Tree → E → ℕ
at_the_root t e = elim e as (λ _. ℕ) [ con n ↦ n | add _ _ ↦ 0 | sub _ _ ↦ 0 | twice _ ↦ 0 | same _ ↦ 0 | neg _ ↦ 0 | var i ↦ elim t as (λ _. ℕ) [ leaf ↦ 0 | node x _ ↦ x ] ]

abbrev keep : {A : Type 0} → Type 0 → A → Type 0
keep T a = T

abbrev says_so : List ℕ → S → Type 0
says_so env (le a b) = Path ℕ (run nat env a) (run nat env b)
says_so env (both p q) = Top
says_so env (given p q) = (h : says_so env p) → keep (says_so env q) h

shut : List ℕ → E → ℕ
shut env e = run nat env e

abbrev says_shut : List ℕ → S → Type 0
says_shut env (le a b) = Le (shut env a) (shut env b)
says_shut env (both p q) = says_shut env p × says_shut env q
says_shut env (given p q) = says_shut env p → says_shut env q

abbrev by_function : (ℕ → ℕ) → E → ℕ
by_function ρ e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ ρ i ]

data Snoc {ℓ} (A : Type ℓ) : Type ℓ where
  lin : Snoc A
  snoc : Snoc A → A → Snoc A

abbrev from_the_end {ℓ} : {A : Type ℓ} → A → Snoc A → ℕ → A
from_the_end d lin i = d
from_the_end d (snoc xs x) zero = x
from_the_end d (snoc xs x) (suc i) = from_the_end d xs i

data Op : Type 0 where
  ov : ℕ → Op
  oo : Op → Op → Op

abbrev by_op : {A : Type 0} → A → List A → Op → A
by_op d env (ov i) = nth d env i
by_op d env (oo a b) = any (by_op d env a) (by_op d env b)

abbrev Square : Type 0
Square = (i j : 𝕀) → ℕ [ ]

abbrev pointwise : List (ℕ → ℕ) → Op → ℕ → ℕ
pointwise env (ov i) n = nth minus env i n
pointwise env (oo a b) n = any (pointwise env a) (pointwise env b) n

abbrev arrows {ℓ} : Type ℓ → Snoc (Type ℓ) → Op → Type ℓ
arrows D env (ov i) = from_the_end D env i
arrows D env (oo a b) = arrows D env a → arrows D env b

axiom erased : ℕ → Top
axiom beside : Top → ℕ → ℕ → ℕ

abbrev with_top : List ℕ → Op → ℕ
with_top env (ov i) = nth 0 env i
with_top env (oo a b) = beside (erased (with_top env a)) (with_top env a) (with_top env b)

abbrev rest : List ℕ → List ℕ
rest nil = nil
rest (cons x xs) = xs

abbrev number_first : ℕ → List ℕ → ℕ
number_first zero xs = nth 0 xs 0
number_first (suc i) xs = number_first i (rest xs)

abbrev by_number : List ℕ → Op → ℕ
by_number env (ov i) = number_first i env
by_number env (oo a b) = plus (by_number env a) (by_number env b)

abbrev forward : Snoc ℕ → List ℕ → List ℕ
forward lin xs = xs
forward (snoc ys y) xs = forward ys (cons y xs)

abbrev from_the_start : Snoc ℕ → Op → ℕ
from_the_start env (ov i) = nth 0 (forward env nil) i
from_the_start env (oo a b) = plus (from_the_start env a) (from_the_start env b)

shut_nth : List ℕ → ℕ → ℕ
shut_nth = nth 0

abbrev by_shut : List ℕ → Op → ℕ
by_shut env (ov i) = shut_nth env i
by_shut env (oo a b) = plus (by_shut env a) (by_shut env b)

abbrev two_ways : Two → ℕ
two_ways one = 0
two_ways two = 1
two_ways (under a) = plus (two_ways a) (closed ((0, 0), 0) a)

data C : Type 0 where
  atom : ℕ → C
  mixed : E → Two → C
  cle : E → E → C
  imp : C → C → C
  guard : E → E → C → C

abbrev holds : List ℕ → Snoc (Type 0) → C → Type 0
holds env ts (atom i) = from_the_end ℕ ts i
holds env ts (mixed a b) = Path ℕ (run alike env a) (closed ((0, 0), 0) b)
holds env ts (cle a b) = Le (run nat env a) (run nat env b)
holds env ts (imp p q) = holds env ts p → holds env ts q
holds env ts (guard a b q) = Le (run nat env a) (run nat env b) → holds env ts q

abbrev Held : Type 0 → Type 1
Held G = (vs : List ℕ) × (ts : Snoc (Type 0)) × (c : C) × Path (Type 0) (holds vs ts c) G
"#;

/// What is said of the first declaration of `text` that is not admitted: its errors and its notes. Nothing if all are admitted.
fn told(text: &str) -> String {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        let open = |s: &Status| !matches!(s, Status::Admitted | Status::Axiom);
        let Some(d) = c.decls.iter().find(|d| open(&d.status)) else {
            return String::new();
        };
        let errors = d.errors.iter().map(|e| e.message.to_string());
        let notes = d.notes.iter().map(|it| it.1.clone());
        format!("{}: {}", d.name, errors.chain(notes).collect::<String>())
    })
}

#[test]
fn the_expression_that_is_found() {
    let binders = "(R : Ring) (x y : R.C) (n : ℕ) (sum : (ℕ → R.C) → R.C) (f : ℕ → R.C) (p : ℕ × ℕ) (g : ℕ × ℕ → ℕ)";
    for (goal, field, found) in [
        (
            "One R (R.add y (R.neg (R.neg x)))",
            "1",
            "sub (var 0) (neg (var 1))",
        ),
        ("One R (R.add x x)", "1", "twice (var 0)"),
        (
            "One R (R.add (R.lit 3) (R.lit n))",
            "1",
            "add (con 3) (var 0)",
        ),
        (
            "One R (R.add (sum (λ i. f i)) (sum f))",
            "1",
            "twice (var 0)",
        ),
        (
            "One R (run R (cons x (cons y nil)) (neg (var 1)))",
            "1",
            "neg (var 0)",
        ),
        ("One nat (plus (suc n) (suc 1))", "1", "add (var 0) (con 2)"),
        ("One nat (plus (g p) (g (p.0, p.1)))", "1", "twice (var 0)"),
        (
            "(e : E) × Path R.C (run R (cons x (cons (R.neg y) nil)) e) (R.add x (R.neg y))",
            "0",
            "add (var 0) (var 1)",
        ),
        (
            "(e : E) × Path ℕ (by_function (λ i. g (i, n)) e) (plus (g (3, n)) 1)",
            "0",
            "add (var 3) (con 1)",
        ),
        (
            "(a b : E) × (vs : List R.C) × Path R.C (run R vs b) y × Path R.C (run R vs a) (R.add x y)",
            "0",
            "add (var 1) (var 0)",
        ),
        (
            "(vs : List R.C) × (es : E × E) × Path R.C (run R vs es.1) y × Path R.C (run R vs es.0) x",
            "1.0",
            "var 1",
        ),
        (
            "One functions (any (any (λ m. m) minus) (plus n))",
            "1",
            "add (neg (var 0)) (var 1)",
        ),
        ("One doubled (swap (n, 0))", "1", "neg (var 0)"),
        ("One doubled (swap p)", "1", "var 0"),
        (
            "One functions (λ m. any minus minus m)",
            "1",
            "twice (var 0)",
        ),
        (
            "(e : E) × Path ℕ (last n (cons 1 nil) e) (plus n 1)",
            "0",
            "add (var 1) (var 0)",
        ),
    ] {
        let said = told(&format!(
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify var\n  is : Path E q.{field} ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
}

/// A clause may hand a field to another evaluator, or to the same at other parameters, and may be a function type or a pair of types.
#[test]
fn statements_are_read_over_terms() {
    for (goal, found) in [
        (
            "Le x y → Le (plus y 1) x × Le 0 y",
            "given (le (var 0) (var 1)) (both (le (add (var 1) (con 1)) (var 0)) (le (con 0) (var 1)))",
        ),
        (
            "(h : Le x x) → Le (first y (size h)) x",
            "given (le (var 0) (var 0)) (le (var 1) (var 0))",
        ),
    ] {
        let said = told(&format!(
            "mod _ (x y : ℕ) (size : Le x x → ℕ) where\n  abbrev q : Said ({goal})\n  q = reify var\n  is : Path S q.1 ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
    for (goal, of, found) in [
        (
            "(e : E) × Path ℕ (deeper 0 vs e) (plus (plus 1 (minus x)) x)",
            "E",
            "add (neg (var 0)) (var 0)",
        ),
        (
            "(s : S) × Path (Type 0) (says_so vs s) (Path ℕ x 1 → Path ℕ 1 x)",
            "S",
            "given (le (var 0) (con 1)) (le (con 1) (var 0))",
        ),
        ("(e : E) × Path ℕ (run nat vs e) 1", "E", "con 1"),
    ] {
        let said = told(&format!(
            "abbrev q : (x : ℕ) → (vs : List ℕ) × {goal}\nq x = reify var\n\nis : (x : ℕ) → Path {of} (q x).1 ({found})\nis x = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
}

/// A clause and a term are held together up to η, and under binders that the parts do not name. With no atoms there is no list.
#[test]
fn up_to_eta_and_under_binders() {
    for (term, found) in [
        ("on_functions (λ a b. plus a b)", Some("one")),
        ("on_pairs ((p.0.0, p.0.1), p.1)", Some("two")),
        ("everywhere (λ n. plus n (on_pairs p))", Some("under two")),
        ("everywhere (λ n. plus n (on_pairs (p.0, n)))", None),
    ] {
        let goal = format!("(p : (ℕ × ℕ) × ℕ) → (e : Two) × Path ℕ (closed p e) ({term})");
        let is = found.unwrap_or("one");
        let said = told(&format!(
            "abbrev q : {goal}\nq p = reify\n\nis : (p : (ℕ × ℕ) × ℕ) → Path Two (q p).0 ({is})\nis p = λ _. {is}"
        ));
        assert_eq!(said.is_empty(), found.is_some(), "{term}: {said}");
    }
}

/// In turn: a part at a type with one element; a left end, and an evaluator's clauses, written η-expanded; a list whose rest comes first; a part of a lower universe;
/// a look-up that goes by the number first; clauses that meet in one field while nothing reads the next; η at a square.
#[test]
fn the_verdict_goes_by_neither_spelling_nor_order() {
    let binders = "{ℓ} (P : Type ℓ) (x y : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) (s : Square)";
    let twice = ("Op", "oo (ov 0) (ov 0)");
    for (goal, field, (of, found)) in [
        (
            "(e : Op) × Path ℕ (with_top (cons x nil) e) (beside (erased y) x x)",
            "0",
            twice,
        ),
        (
            "(e : Op) × Path (ℕ → ℕ) (λ n. by_op f nil e n) (any f f)",
            "0",
            twice,
        ),
        (
            "(e : Op) × Path (ℕ × ℕ) ((by_op p nil e).0, (by_op p nil e).1) (any p p)",
            "0",
            twice,
        ),
        (
            "(vs : List (ℕ → ℕ)) × (e : Op) × Path (ℕ → ℕ) (pointwise vs e) (any f f)",
            "1",
            twice,
        ),
        (
            "(vs : Snoc (Type 0)) × (e : Op) × Path (Type 0) (arrows ℕ vs e) (E → Two)",
            "1",
            ("Op", "oo (ov 0) (ov 1)"),
        ),
        (
            "(vs : Snoc (Type ℓ)) × (e : Op) × Path (Type ℓ) (arrows P vs e) (E → P)",
            "1",
            ("Op", "ov 0"),
        ),
        (
            "(e : Op) × Path ℕ (by_number (cons x (cons y nil)) e) (plus y 0)",
            "0",
            ("Op", "oo (ov 1) (ov 2)"),
        ),
        ("Held (Path ℕ (plus x x) x)", "2", ("C", "atom 0")),
        (
            "(e : Op) × Path Square (λ i j. by_op s nil e i j) (λ i j. any s s i j)",
            "0",
            twice,
        ),
    ] {
        let said = told(&format!(
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify (ov, var, atom)\n  is : Path {of} q.{field} ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
    let text = "it : (x : ℕ) (h : One nat 1 × Path ℕ x 1) → One nat 1 × Path ℕ x 1\nit x h = first_of (reify var, assumption)";
    assert_eq!(told(text), "");
}

/// In turn: a type former that is applied in part; η where the clause's type waits for a field; one tuple at two types; one line at two numbers of dimensions; a field alone beside a call; one function at two places.
#[test]
fn goals_that_convert_get_one_expression() {
    let text = "data Prod (A B : Type 0) : Type 0 where
axiom Map : (Type 0 → Type 0) → Type 0
axiom At : (A : Type 0) → A → Type 0
axiom some : (A : Type 0) → A
axiom pairs : List ℕ × ℕ → List E × ℕ → ℕ
axiom lines : List ((i : 𝕀) → ((j : 𝕀) → ℕ [ ]) [ ]) → List ((i j : 𝕀) → ℕ [ ]) → ℕ
axiom times : ℕ → ℕ → ℕ
axiom of_two : (ℕ → ℕ) → (ℕ → ℕ) → ℕ
data U : Type 0 where
