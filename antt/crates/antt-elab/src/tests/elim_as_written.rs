// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An eliminator that no call stands for is printed as one writes it, `elim e as P [ … ]`, and such an `elim` states its type.
//! Each text here is read, printed, and the print is the text.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

abbrev len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len A n nil = zero
len A n (cons k a v) = suc (len A k v)

data IVec (A : Type 0) : ℕ → Type 0 where
  inil : IVec A zero
  icons : {n : ℕ} → A → IVec A n → IVec A (suc n)

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree
  sup : (ℕ → Tree) → Tree

data Empty : Type 0 where

data Sus (A : Type 0) : Type 0 where
  no : Sus A
  so : Sus A
  mer : (a : A) (i : 𝕀) → Sus A [ i = 0 ↦ no | i = 1 ↦ so ]

data Sq (A : Type 0) : Type 0 where
  pt : Sq A
  sq : (a : A) (i j : 𝕀) → Sq A [ i = 0 ↦ pt | i = 1 ↦ pt | j = 0 ↦ pt | j = 1 ↦ pt ]

data Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  squash : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, options)
    })
}

/// `p : binders → goal`, `p = ?` under its binders' names: the one goal as antt prints it. Nothing is refused.
fn printed(binders: &str, names: &str, goal: &str) -> String {
    let c = check(&format!("p : {binders} → {goal}\np {names} = ?\n"));
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert!(d.errors.is_empty(), "{:?}", d.errors[0].message.to_string());
    d.goals[0].goal.as_ref().expect("a type").glued.clone()
}

/// What is written comes back as it was written.
#[track_caller]
fn comes_back(binders: &str, names: &str, goal: &str) {
    assert_eq!(printed(binders, names, goal), goal);
}

#[test]
fn a_written_elim_is_printed_as_it_was_written() {
    comes_back(
        "(A : Type 0) (n : ℕ) (v : Vec A n)",
        "A n v",
        "Box ℕ (elim v as (λ k w. ℕ) [ nil ↦ 0 | cons k a (w → h) ↦ suc h ])",
    );
}

/// A hypothesis that the body does not mention is not named. An infinitary field has one too.
#[test]
fn a_hypothesis_is_named_where_it_is_used() {
    comes_back(
        "(s : Tree)",
        "s",
        "Box ℕ (elim s as (λ y. ℕ) [ leaf ↦ 0 | node (l → hl) r ↦ hl | sup (f → hf) ↦ hf 0 ])",
    );
}

#[test]
fn an_implicit_field_is_given_by_its_name() {
    comes_back(
        "(A : Type 0) (n : ℕ) (v : IVec A n)",
        "A n v",
        "Box ℕ (elim v as (λ k w. ℕ) [ inil ↦ 0 | icons {n = k} a (w → h) ↦ plus k h ])",
    );
}

#[test]
fn a_path_constructors_dimensions_follow_its_fields() {
    comes_back(
        "(x : S¹)",
        "x",
        "Box S¹ (elim x as (λ y. S¹) [ base ↦ base | loop i ↦ loop i ])",
    );
    comes_back(
        "(A : Type 0) (s : Tr A)",
        "A s",
        "Box (Tr A) (elim s as (λ y. Tr A) [ inc a ↦ inc a | squash (x → hx) (y → hy) i ↦ squash hx hy i ])",
    );
}

/// At a path type, applied to a dimension: the motive is written, so the text fixes the type, and the boundary is left out.
#[test]
fn applied_to_a_dimension_it_carries_no_boundary() {
    // (antt prints a type of paths as `Path A a b`)
    assert_eq!(
        printed(
            "(n : ℕ) (j : 𝕀)",
            "n j",
            "Box S¹ ((elim n as (λ x. (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)",
        ),
        "Box S¹ ((elim n as (λ x. Path S¹ base base) [ zero ↦ λ i. base | suc m ↦ λ i. loop i ]) j)"
    );
}

/// A path constructor's case whose body is itself a path: the method is one run of abstractions over dimensions, of which the pattern names the
/// first. The rest is the body's, and is written `λ k.` as any other is.
#[test]
fn a_path_cases_body_that_is_a_path_is_written_with_a_lambda() {
    comes_back(
        "(x : S¹)",
        "x",
        "Box (Path S¹ base base) (elim x as (λ y. Path S¹ base base) [ base ↦ λ k. base | loop i ↦ λ k. base ])",
    );
}

/// A path constructor's case at a field of an empty type, whose body is a path that the field's `elim` with no case gives, applied to the case's dimension: it is
/// printed as it was written.
#[test]
fn a_path_case_whose_body_is_a_path_from_an_empty_field_is_applied_to_its_dimension() {
    comes_back(
        "(x : Sus Empty)",
        "x",
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ 0 | so ↦ 1 | mer a i ↦ (elim a as (λ a'. Path ℕ 0 1) [ ]) i ])",
    );
    // (beside a variable in view that has the dimension's name)
    comes_back(
        "(i : ℕ) (x : Sus Empty)",
        "i x",
        "Box ℕ (elim x as (λ x'. ℕ) [ no ↦ i | so ↦ i | mer a i' ↦ (elim a as (λ a'. Path ℕ i i) [ ]) i' ])",
    );
}

/// So with two dimensions.
#[test]
fn a_path_case_whose_body_is_a_square_from_an_empty_field_is_applied_to_both_dimensions() {
    comes_back(
        "(x : Sq Empty)",
        "x",
        "Box ℕ (elim x as (λ x'. ℕ) [ pt ↦ 0 | sq a i i' ↦ (elim a as (λ a'. (i'' j : 𝕀) → ℕ [ i'' = 0 ↦ 0 | i'' = 1 ↦ 0 | j = 0 ↦ 0 | j = 1 ↦ 0 ]) [ ]) i i' ])",
    );
}

#[test]
fn a_data_type_with_no_constructor_has_no_case() {
    comes_back("(e : Empty)", "e", "Box ℕ (elim e as (λ y. ℕ) [ ])");
}

/// In parentheses where it is applied, and bare as a case's or a λ's body.
#[test]
fn it_stands_in_parentheses_where_it_is_applied() {
    comes_back(
        "(n m : ℕ)",
        "n m",
        "Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m)",
    );
    comes_back(
        "(s : Tree)",
        "s",
        "Box (ℕ → ℕ) (λ n. elim n as (λ y. ℕ) [ zero ↦ elim s as (λ y. ℕ) [ leaf ↦ n | node l r ↦ 0 | sup f ↦ 0 ] | suc (m → h) ↦ suc h ])",
    );
}

/// With its motive written an `elim` states its type, so it may be applied. What is read is the eliminator: in `a` it converts with the function by clauses that
/// was compiled to the same one. Also at a scrutinee that is no variable, whose type's index is none either: in `b` it converts with a function whose body is that
/// `elim`. A function by clauses at an indexed family takes the index's equation, so its stuck call is another term: `b'` is refused.
#[test]
fn an_elim_with_its_motive_states_its_type() {
    let c = check(
        "a : (n m : ℕ) → Box ℕ ((elim n as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m) → Box ℕ (plus n m)
a n m x = x

abbrev len' : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len' A n v = elim v as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]

b : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len' A (plus n m) (f zero)) zero)
b A n m f x = x

b' : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) as (λ k w. ℕ) [ nil ↦ zero | cons k a (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len A (plus n m) (f zero)) zero)
b' A n m f x = x

c : (n : ℕ) → ℕ
c n = let r = elim n as (λ x. ℕ) [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    for name in ["a", "b", "c"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    }
    let refused = c.decls.iter().find(|d| d.name == "b'").expect("b'");
    assert_eq!(refused.errors[0].kind.name(), "TypeMismatch");
}

/// Where the type that is expected of an `elim` with its motive written lacks a level, the type that the `elim` states gives it: in `a` the level of
/// `Prim.Path`, in `b` the universe of an outer `elim`'s motive. antt prints terms of both kinds. The other three were
/// admitted before, and their inner `elim`, which has no motive of its own, needs the universe from outside. In `c` a metavariable stands in the
/// expected type, and the `elim` waits until the second argument tells `A`. In `d` and `e` the level is open when the `elim` is reached, and is to
/// be solved before the motive is read: `d` by reading the scrutinee; `e` has an implicit argument of the unit type beside it.
#[test]
fn an_elim_with_its_motive_determines_the_type_that_is_expected_of_it() {
    let c = check(
        "a : (m : ℕ) (x : elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ])
  → Prim.Path (elim m as (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ]) x x
a m x = λ i. x

b : (A : Type 0) (n : ℕ) (v : Vec A n) → ℕ
b A n v =
  let r = elim v as (λ k. elim k as (λ j. Vec A j → Type 0) [ zero ↦ λ w. ℕ | suc j ↦ λ w. ℕ ]) [ nil ↦ zero | cons k a w ↦ zero ]
  in zero

pick : {A : Type 0} → A → A → ℕ
pick x y = zero

c : ℕ → ℕ
c y = pick (elim zero as (λ k. elim k [ zero ↦ ℕ | suc n ↦ ℕ ]) [ zero ↦ zero | suc n ↦ zero ]) y

toZ : ℕ → ℕ
toZ n = zero

over {ℓ} : {A : Type ℓ} → (A → Type ℓ) → ℕ
over f = zero

d : ℕ
d = over (λ x. elim (toZ x) as (λ k. elim zero [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])

data At (u : Prim.Unit {0}) : Type 0 where
  mk : At u

here : {u : Prim.Unit {0}} → At u
here = mk

beside {ℓ} : {A : Type ℓ} → A → Type ℓ → ℕ
beside x y = zero

e : ℕ
e = beside here (elim zero as (λ k. elim k [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])
",
    );
    for name in ["a", "b", "c", "d", "e"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
        assert_eq!(d.status, crate::session::Status::Admitted, "{name}");
    }
}

/// In a pattern a name that means an item is read as a constructor. So a case's binder is not spelled like one: `k` is taken by the context, and `k'` is
/// a constructor of the field's own type, with which `w k' ↦ eat k'` would be a nested match.
#[test]
fn a_cases_binder_is_not_spelled_like_an_item() {
    let c = check(
        "data U : Type 0 where
  k' : U

data W : Type 0 where
  w : U → W

eat : U → ℕ
eat u = zero

p : (k : ℕ) (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w k ↦ eat k ])
p k v = ?
",
    );
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(
        d.goals[0].goal.as_ref().expect("a type").glued,
        "Box ℕ (elim v as (λ m. ℕ) [ w k'' ↦ eat k'' ])"
    );
}

/// The prelude's names are open everywhere: `tt` is `Unit`'s constructor.
#[test]
fn a_cases_binder_is_not_spelled_like_an_item_of_the_prelude() {
    let c = check(
        "data W : Type 0 where
  w : (tt : Unit {0}) → W

p : (v : W) → Box ℕ (elim v as (λ m. ℕ) [ w _ ↦ zero ])
p v = ?
",
    );
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(
        d.goals[0].goal.as_ref().expect("a type").glued,
        "Box ℕ (elim v as (λ m. ℕ) [ w tt' ↦ 0 ])"
    );
}

/// antt writes neither an `out_s` nor a face's proof, so what it prints can have a scrutinee of a cubical subtype, or one that is a partial element. It is
/// read: they are put in.
#[test]
fn a_scrutinee_of_a_subtype_leaves_it() {
    let c = check(
        "a : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → Box ℕ (let y : ℕ = s in elim y as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
  → Box ℕ (elim s as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
a i s x = x

b : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → ℕ
b i s = elim s [ zero ↦ zero | suc k ↦ k ]

c : (i : 𝕀) (p : [ i = 0 ] → ℕ) → [ i = 0 ] → ℕ
c i p = elim p as (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ]
",
    );
    for name in ["a", "b", "c"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert!(d.errors.is_empty(), "{name}: {}", d.errors[0].message);
    }
}

/// Neither the scrutinee nor the motive is read twice: a hole in either is one goal.
#[test]
fn a_hole_in_the_scrutinee_or_the_motive_is_one_goal() {
    let c = check(
        "g : (f : ℕ → ℕ) (m : ℕ) → ℕ
g f m = (elim (f ?) as (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m

h : (n m : ℕ) → ℕ
h n m = (elim n as (λ x. ℕ → ?) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m
",
    );
    for name in ["g", "h"] {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(
            d.goals.len(),
            1,
            "{name}: {:?}",
            d.errors.first().map(|e| e.message.to_string())
        );
    }
}

/// Over a signature of several sorts the display writes `as P Q`, a motive for each sort, and the cases of every sort (it is read as the display writes
/// it). A plain `elim` on one sort gives the others the motive `Unit` and the cases `record {}`: the print leaves those out again.
#[test]
fn a_mutual_family_is_written_with_a_motive_for_each_sort() {
    let c = check(
        "mutual
  data Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  data Od : Type 0 where
    os : Ev → Od

m : (e : Ev) → Box ℕ (elim e [ ez ↦ zero | es o ↦ zero ])
m e = ?

both : (e : Ev) → Box ℕ (elim e as (λ _. ℕ) (λ _. ℕ) [ ez ↦ zero | es (o → h) ↦ h | os (e' → h) ↦ suc h ])
both e = ?
",
    );
    let shown = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        assert!(d.errors.is_empty(), "{}", d.errors[0].message);
        d.goals[0].goal.as_ref().expect("a type").glued.clone()
    };
    assert_eq!(
        shown("m"),
        "Box ℕ (elim e as (λ x. ℕ) [ ez ↦ 0 | es o ↦ 0 ])"
    );
    assert_eq!(
        shown("both"),
        "Box ℕ (elim e as (λ x. ℕ) (λ x. ℕ) [ ez ↦ 0 | es (o → h) ↦ h | os (e' → h) ↦ suc h ])"
    );
}

/// Without its motive, or without its scrutinee, it is still only checked.
#[test]
fn an_elim_without_its_motive_is_still_only_checked() {
    let c = check(
        "d : (n : ℕ) → ℕ
d n = let r = elim n [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    let d = c.decls.iter().find(|d| d.name == "d").expect("d");
    assert_eq!(d.errors[0].kind, EK::CannotInfer);
    let said = d.errors[0].message.to_string();
    assert!(
        said.contains("inferred only if its scrutinee and its motive are written"),
        "{said}"
    );
}

/// The call that an eliminator was compiled from comes first.
#[test]
fn a_call_is_still_shown_as_the_call() {
    assert_eq!(
        printed("(n m : ℕ)", "n m", "Box ℕ (plus (suc n) m)"),
        "Box ℕ (plus (suc n) m)"
    );
    let c = check("q : (n m : ℕ) → Box ℕ (plus (suc n) m)\nq n m = ?\n");
    let d = c.decls.iter().find(|d| d.name == "q").expect("q");
    let normal = d.goals[0].goal.as_ref().expect("a type").normal.clone();
    assert_eq!(normal.as_deref(), Some("Box ℕ (suc (plus n m))"));
}

/// An `elim` with no motive written makes its motive from the goal. A goal whose parts are shared in memory is written into the motive with its sharing kept, by
/// `let`s, once it is too large to write as a tree. As a tree, thirty doublings would not fit in a task's steps, and at sixteen the elaborator and the
/// kernel took six million steps each.
#[test]
fn an_elim_at_a_goal_whose_parts_are_shared_writes_no_tree() {
    let lets: String = (1..=30)
        .map(|i| {
            let half = match i {
                1 => "a".to_string(),
                _ => format!("z{}", i - 1),
            };
            format!("let z{i} : Pr = sep {half} {half} in ")
        })
        .collect();
    let goal = format!("{lets}sep z30 z30");
    let c = check(&format!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a c : Pr) (kk : (P : Pr) → ent P c) where

  on-a-constructor : ent ({goal}) c
  on-a-constructor = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ]

  on-a-variable : (n : ℕ) → ent ({goal}) c
  on-a-variable n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  in-a-let : ent a c
  in-a-let = let g : Pr = {goal} in let h : ent g c = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ] in kk a

  -- the goal names the scrutinee, beside what is shared
  over-the-scrutinee : (f : ℕ → Pr) (n : ℕ) → ent (sep (f n) ({goal})) c
  over-the-scrutinee f n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  -- a pretype, which no motive lands in: the body is the function's own split, which takes `i` in first
  a-line : (n : ℕ) → (i : 𝕀) → ent ({goal}) c
