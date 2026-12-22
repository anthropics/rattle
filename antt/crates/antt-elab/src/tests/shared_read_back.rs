

























































            "\
            "\
            "{ID}
            .collect();
            .collect();
            .collect();
            .collect();
            .map(|i| format!("let w{i} : Pr = sep w{} w{} in ", i - 1, i - 1))
            .map(|i| format!("let y{i} : Pr = sep y{} y{} in ", i - 1, i - 1))
            .map(|i| format!("let y{i} : Pr = sep y{} z{} in ", i - 1, i - 1))
            .map(|i| format!("let z{i} : Pr = sep z{} z{} in ", i - 1, i - 1))
            n + 2
            zeros = "zero ∷ ".repeat(64)
        "\
        "{at_24} {at_25}"
        "{at_24} {at_25}"
        "{ID}
        "{ID}
        "{ID}
        "{ID}
        "{one}, {two}, {four}"
        )
        )
        )
        .clone()
        .unwrap_or_else(|| panic!("no declaration {n}: {:?}", c.decls))
        at_24 < 12_000 && at_25 < at_24 + at_24 / 4,
        at_24 < 6_000 && at_25 < at_24 + at_24 / 4,
        format!(
        format!(
        format!(
        let beside: String = (2..=n)
        let halves: String = (2..=n)
        let ws: String = (2..=n + 2)
        let ys: String = (2..=n)
        two < one * 5 / 2 && four < two * 5 / 2,
        with(&text(1, &text_with(last)), steps);
        zeros = "zero ∷ ".repeat(64),
        zeros = "zero ∷ ".repeat(64),
    (c.decls.iter().find(|d| d.name == n))
    (steps(c), decl(c, "all").steps.elaboration)
    )
    );
    );
    );
    );
    );
    );
    );
    // (the same behind a binder)
    assert!(
    assert!(
    assert!(
    assert!(all < 100_000 && two < one * 5 / 2, "{all}, {one}, {two}");
    assert!(all < 100_000 && two < one * 5 / 2, "{all}, {one}, {two}");
    assert!(all < 20_000, "{all}");
    assert!(all < 20_000, "{all}");
    assert!(all < 330_000, "{all}");
    assert!(all < 50_000, "{all}");
    assert!(all < 60_000 && all_four < 200_000, "{all}, {all_four}");
    assert!(all < 620_000, "{all}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    d.steps.elaboration + d.steps.kernel
    for last in ["none B", "none (ℕ → B)", "[]"] {
    format!(
    let (_, two) = with(&text(4, BY_A_DATA_TYPE), both);
    let (_, two) = with(&text(4, by_a_path), both);
    let (_, two) = with(&text(4, under_a_variable), both);
    let (all, one) = with(&text(2, BY_A_DATA_TYPE), both);
    let (all, one) = with(&text(2, by_a_path), both);
    let (all, one) = with(&text(2, under_a_variable), both);
    let (all_four, four) = with(&text(8, BY_A_DATA_TYPE), both);
    let (at_24, at_25) = (with(&text(24), steps), with(&text(25), steps));
    let (at_24, at_25) = (with(&tree(24), steps), with(&tree(25), steps));
    let a_function = format!(
    let all = with(&text(1, &a_function), steps);
    let all = with(&text(1, &boxed), steps);
    let all = with(&text(1, &dependent), steps);
    let all = with(&text(1, &records), steps);
    let all = with(&text(1, types), steps);
    let boxed = format!(
    let by_a_path = "\
    let d = decl(c, "all");
    let dependent = format!(
    let records = format!(
    let size = format!("{}zero{}", "suc (".repeat(hundreds), ")".repeat(hundreds));
    let src = src.to_string();
    let text = |n: usize| {
    let text_with = |last: &str| {
    let tree = |n: usize| {
    let types = "\
    let under_a_variable = "\
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    }
    };
    };
    };
  [] : List A
  a b : Pr
  a b : Pr
  box : Box A
  box : List ℕ → Box L
  box : Pr → Box m
  holds : (P : Pr) → Holds P
  holds : (X : Pr) → Holds X
  leaf : Tree
  node : Tree → Tree → Tree
  one : ℕ
  pair : A → B → Pair A B
  refl : Id a a
  refl : Id a a
  sep : Pr → Pr → Pr
  sep : Pr → Pr → Pr
  suc : ℕ → ℕ
  trio : (x : Tree) → Tag x → Tag x → Three
  two : ℕ
  zero : ℕ
  ◌∷◌ : A → List A → List A
"
"
"
",
",
",
",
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
#[test]
#[test]
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `Q` is asked of the memory. Both start as variables, so nothing computes away: the memory after n steps is n nested calls of `set`, the
//! A blank's solution costs as its graph, and not as its tree (spec §5.9).
//! k-th of which holds a chain of k calls of `◌++◌`. In memory each chain holds the one before it as one node. Written as a tree
//! the memory has some n² / 2 calls.
//! The texts: `exec n m c Q` runs n steps. Each lengthens the list `c` by one element and stores it in the memory `m`, and at the end
/// [`steps`], and those of the elaboration alone, whose growth these tests hold
/// `hundreds`: how many hundred steps `size` is.
/// `rfl`'s `a` is solved while the `B` of `none B` is open: `zero`, which settles it, comes after.
/// `rfl`'s hidden `a` is solved by the memory. As a tree that took 0.6 M steps at 100, 2.4 M at 200 and 9.4 M at 400, and met the step limit
/// `x` is a tree 24 deep, each level one node, and `t` is `tag x x`, of type `Tag x`. Written out, that type has 2²⁴ leaves.
/// A part may stand in the TYPE of another: `x : Box yₙ`.
/// A type can hold what the value does not: `box (zero ∷ …)` has 130 nodes, and its type is `Box m`, where `m` is the memory. Sharing the part does not write that type out.
/// A type former's application is a part like any other: `A` is solved by `Pair (Pair …) (Pair …)`, 24 deep, each level one node. Written
/// all the steps of `all`
/// And under a TERM binder of conversion's, here the `n` of `?f n`.
/// at 800. The elaboration now grows linearly.
/// dimension.
/// One shared part may hold another that also stands beside it: `zₖ` stands twice in `zₖ₊₁`, and once in `yₖ₊₁ = sep yₖ zₖ`.
/// out that is 2²⁴ names.
/// So is a record: each holds the one before in both fields.
/// The same where the blank is solved under a binder that conversion has gone under: a path type's end points are compared under its
/// What `f` makes of the checked `src`.
[] ++ ys = ys
abbrev all : (c0 : List ℕ) → One
abbrev all : (f : Both → ℕ) (r : Both) → grow f (ten + ten + suc (suc (suc (suc zero)))) r (λ m. Id m m)
abbrev all : (g : (Y : Pr) → Box Y → Box Y → Pr) → let y1 : Pr = sep a a in {ys}let w1 : Pr = sep b b in {ws}let x : Box y{n} = box w{} in Holds (g y{n} x x)
abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. (f : Box m → Box m → Box m → ℕ) → let p : Box m = box ({zeros}[]) in Id {{A = ℕ}} (f p p p) (f p p p))
abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. (g : List ℕ → ℕ → Box m) (f : (ℕ → Box m) → (ℕ → Box m) → (ℕ → Box m) → ℕ) → let p : ℕ → Box m = g ({zeros}[]) in Id {{A = ℕ}} (f p p p) (f p p p))
abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. Id m m)
abbrev all : (m0 : Mem) (c0 : List ℕ) → exec size m0 c0 (λ m. Path Mem m m)
abbrev all : (start : ℕ → Mem) (c0 : List ℕ) → ((n : ℕ) → exec size (start n) c0 Q) → One
abbrev all : (tag : (x : Tree) → Tree → Tag x) → grow (ten + ten + suc (suc (suc (suc zero)))) leaf (λ x. let t : Tag x = tag x x in Id (trio x t t) (trio x t t))
abbrev all : dup (ten + ten + suc (suc (suc (suc zero)))) ℕ Box
abbrev all : Holds (let z1 : Pr = sep a a in {halves}let y1 : Pr = sep b a in {beside}sep y{n} z{n})
abbrev dup : ℕ → Type 0 → (Type 0 → Type 0) → Type 0
abbrev empty : {A : Type 0} → Box A
abbrev exec : ℕ → Mem → List ℕ → (Mem → Type 0) → Type 0
abbrev ext : {f : ℕ → Mem} → ((n : ℕ) → Q (f n)) → One
abbrev fix : {{B : Type 0}} (c : List ℕ) → top c ({last}) (λ m. Id m m) → B → One
abbrev grow : (Both → ℕ) → ℕ → Both → (Both → Type 0) → Type 0
abbrev grow : ℕ → Tree → (Tree → Type 0) → Type 0
abbrev Mem : Type 0
abbrev none : (B : Type 0) → List ℕ
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev rfl : {A : Type 0} {a : A} → Id a a
abbrev rfl : {A : Type 0} {a : A} → Id a a
abbrev rfl : {A : Type 0} {a : A} → Path A a a
abbrev set : Mem → ℕ → List ℕ → Mem
abbrev size : ℕ
abbrev ten : ℕ
abbrev top : List ℕ → List ℕ → (Mem → Type 0) → Type 0
abbrev ◌*◌ : ℕ → ℕ → ℕ
abbrev ◌++◌ : {{A : Type 0}} → List A → List A → List A
abbrev ◌+◌ : ℕ → ℕ → ℕ
all = empty
all = holds _
all c0 = fix c0 rfl zero
all f r = rfl
all g = holds _
all m0 c0 = rfl
all m0 c0 = rfl
all m0 c0 = λ f. rfl
all m0 c0 = λ g f. rfl
all start c0 w = ext w
all tag = rfl
const BY_A_DATA_TYPE: &str = "\
const ID: &str = "\
data Box (A : Type 0) : Type 0 where
data Box (L : Mem) : Type 0 where
data Box (L : Mem) : Type 0 where
data Box (m : Pr) : Type 0 where
data Holds : Pr → Type 0 where
data Holds : Pr → Type 0 where
data Id {A : Type 0} (a : A) : A → Type 0 where
data Id {A : Type 0} (a : A) : A → Type 0 where
data List (A : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pr : Type 0 where
data Pr : Type 0 where
data Q : Mem → Type 0 where
data Tag : Tree → Type 0 where
data Three : Type 0 where
data Tree : Type 0 where
data ℕ : Type 0 where
dup (suc n) T Q = let T' : Type 0 = Pair T T in dup n T' Q
dup zero T Q = Q T
empty = box
exec (suc n) m c Q = let c' : List ℕ = c ++ (zero ∷ []) in exec n (set m zero c') c' Q
exec zero m c Q = Q m
ext w = record {}
fix c p b = record {{}}
fn a_part_that_stands_in_another_part_and_beside_it_is_shared() {
fn a_part_that_stands_in_the_type_of_another_is_shared() {
fn a_part_whose_type_is_larger_than_itself_costs_no_more() {
fn a_record_that_shares_costs_as_its_graph() {
fn a_solution_that_shares_costs_a_line() {
fn a_solution_that_shares_may_hold_an_open_blank() {
fn a_solution_under_a_dimension_that_conversion_has_bound_shares_too() {
fn a_solution_under_a_variable_that_conversion_has_bound_shares_too() {
fn a_type_that_shares_costs_as_its_graph() {
fn both(c: &Checked) -> (u64, u64) {
fn decl(c: &Checked, n: &str) -> DeclReport {
fn steps(c: &Checked) -> u64 {
fn text(hundreds: usize, rest: &str) -> String {
fn the_type_of_a_shared_part_is_shared() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
grow (suc n) x Q = let y : Tree = node x x in grow n y Q
grow f (suc n) r Q = let s : Both = record {{ one = f r ; two = f r }} in grow f n s Q
grow f zero r Q = Q r
grow zero x Q = Q x
infixl 6 ◌+◌
infixl 7 ◌*◌
infixr 5 ◌++◌
infixr 5 ◌∷◌
Mem = List (List ℕ)
none B = []
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
record Both : Type 0 where
record One : Type 0 where
rfl = refl
rfl = refl
rfl {a = a} = λ i. a
set (x ∷ m) (suc n) c = x ∷ set m n c
set (x ∷ m) zero c = c ∷ m
set [] n c = c ∷ []
size = {size} * (ten * ten)
suc n * m = m + n * m
suc n + m = suc (n + m)
ten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
top c d Q = let s : List ℕ = c ++ ({zeros}[]) in Q (s ∷ s ∷ s ∷ s ∷ d ∷ [])
use crate::session::{Checked, DeclReport, Status, check_file};
zero * m = zero
zero + m = m
{rest}"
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
}
}
}
