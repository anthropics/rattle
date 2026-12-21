// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts in which a term, a solution or a side must wait for its type. Each ends as its test says, and nothing breaks on the way.

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

/// `PRELUDE` and then `text`, checked.
fn run(text: &str) -> Checked {
    check_fixture(Box::leak(format!("{PRELUDE}\n{text}\n").into_boxed_str()))
}

/// `text`, which stands alone as a fixture does, checked.
fn check_fixture(text: &'static str) -> Checked {
    let c =
        antt_terms::with_large_stack(move |stack| check_file_with(text, CheckOptions::on(stack)));
    super::internal::none(super::internal::in_checked("the text", &c));
    c
}

/// A value that is carried stands in comparisons at a recursive call like a written argument, so an ill-typed one would be reported here.
#[test]
fn what_is_carried_to_a_recursive_call_is_well_typed_where_it_is_compared() {
    macro_rules! fixture {
        ($name:literal) => {
            include_str!(concat!(
                "../../../../fixtures/surface/accept/clauses/",
                $name,
                ".antt"
            ))
        };
    }
    let texts = [
        fixture!("AnImplicitLeftOutOfARecursiveCallIsDecidedByALaterArgumentTwin"),
        fixture!("ARecursiveCallDescendsOnAnImplicitThatItLeavesOutTwin"),
        fixture!("AnImplicitLeftOutIsAVariableThatOnlyAnotherPatternNames"),
        fixture!("AFieldLeftBlankIsWhatTheClauseAsWrittenDecides"),
        fixture!("CourseOfValuesIndexedOwnPatternBesideACallOneDeep"),
        fixture!("OneWrittenBlankThatIsTwoBlanksIsNotCarried"),
    ];
    for text in texts {
        for d in &check_fixture(text).decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    }
}

fn decl<'a>(c: &'a Checked, name: &str) -> &'a DeclReport {
    c.decls.iter().find(|d| d.name == name).unwrap()
}

const PRELUDE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

abbrev pub F : ℕ → Type 0
F zero = ℕ → ℕ
F (suc n) = ℕ

abbrev pub dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pub «use» : (n : ℕ) → F n → ℕ
«use» zero g = g zero
«use» (suc n) y = dbl y

pub data D : (n : ℕ) → F n → Type 0 where
  mk : (n : ℕ) (x : F n) → D n x

abbrev pub pick : (n : ℕ) → {H : F n} → (D n H → ℕ) → ℕ
pick n {H = H} f = «use» n H
";

/// The annotation `D 2 zero` meets the domain `D (dbl ?k) ?H`. `2 ≟ dbl ?k` must wait, and the type of the next place, `F (dbl ?k)`, mentions that place. So the comparison stops there (spec §5.3 "A comparison stops where it must wait"), and `?H := zero` is given only when `e1` has decided `k`. `?H : F (dbl ?k)` is not known to be `ℕ`.
#[test]
fn no_solution_is_given_past_a_place_that_waits() {
    let c = run(
        "abbrev good : ℕ
good = let k : ℕ = _ in let r : ℕ = pick (dbl k) (λ (z : D (suc (suc zero)) zero). zero) in let e1 : Eq ℕ k (suc zero) = rfl in let e2 : Eq ℕ r zero = rfl in zero",
    );
    let good = decl(&c, "good");
    assert_eq!(good.status, Status::Admitted, "{:?}", good.errors);
}

#[test]
fn the_same_text_where_nothing_waits() {
    let c = run(
        "abbrev good : ℕ
good = let k : ℕ = suc zero in let r : ℕ = pick (dbl k) (λ (z : D (suc (suc zero)) zero). zero) in let e2 : Eq ℕ r zero = rfl in zero",
    );
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

#[test]
fn a_variable_that_a_solution_is_shown_as_is_held_against_the_record() {
    let c = run("data At (a : ℕ) : Type 0 where
  at : At a

abbrev Both : ℕ × ℕ → Type 0
Both u = At u.0 × At u.1

pair : (u : ℕ × ℕ) → Both u → ℕ
pair u h = zero

read : (r : ℕ × ℕ) (h : At r.0 × At r.1) → ℕ
read r h = pair _ h

swapped : (r : ℕ × ℕ) (h : At r.1 × At r.0) → ℕ
swapped r h = pair _ h");
    for name in ["read", "swapped"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    }
}

/// The mode switch. `one : ℕ` is wanted at `F k`, and `ℕ ≟ F ?k` is put off. A metavariable of type `F ?k` stands for `one` until `e` decides `k` (spec §5.3 "A term waits for its type"), so what the constructor's rule compares at `F ?k` has that type.
#[test]
fn what_stands_for_a_term_that_waits_has_the_type_expected() {
    let c = run("abbrev one : ℕ
one = suc zero

abbrev good : ℕ
good = let k : ℕ = _ in let b : D k one = mk k one in let e : Eq ℕ k (suc zero) = rfl in zero");
    let good = decl(&c, "good");
    assert_eq!(good.status, Status::Admitted, "{:?}", good.errors);
}

/// A comparison under a binder whose own type holds a blank, `y : F ?k`. Were that reading wrong, the kernel would refuse `y`, or the question would be skipped.
#[test]
fn a_variable_whose_type_holds_a_blank_is_bound_again() {
    let c = run(
        "abbrev good : ℕ
good = let k : ℕ = _ in let f : F k → ℕ = λ y. (let e : Eq (F k) y y = rfl in zero) in let e : Eq ℕ k (suc zero) = rfl in zero",
    );
    let good = decl(&c, "good");
    assert_eq!(good.status, Status::Admitted, "{:?}", good.errors);
}

/// A comparison has not held if a constraint that its own solution woke has failed. In both texts `ℕ ≟ F ?k` waits, and `e`'s comparison decides `k` and wakes it.
#[test]
fn a_comparison_that_wakes_a_failure_has_not_held() {
    let text = |k: &str| {
        format!(
            "abbrev one : ℕ
one = suc zero

abbrev t : ℕ
t = let k : ℕ = _ in let x : F k = one in let e : Eq ℕ k {k} = rfl in zero"
        )
    };
    let (right, wrong) = (run(&text("(suc zero)")), run(&text("zero")));
    let (right, wrong) = (decl(&right, "t"), decl(&wrong, "t"));
    assert_eq!(right.status, Status::Admitted, "{:?}", right.errors);
    assert_ne!(wrong.status, Status::Admitted);
}

/// Rule 3's index equation. The call `f (sel m n) v` is the induction hypothesis only if `suc n ≡ suc (sel ?m n)`, which cannot be decided until `m` is. A metavariable stands for the `refl` that the hypothesis takes (spec §5.3 "A rule fits a term in hand").
#[test]
fn the_refl_of_an_index_equation_waits_for_its_ends() {
    let c = run("data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev sel : ℕ → ℕ → ℕ
sel zero n = n
sel (suc m) n = zero

abbrev f : (n : ℕ) → Vec ℕ (suc n) → ℕ
f zero (cons a v) = zero
f (suc n) (cons a v) = let m : ℕ = _ in let r : ℕ = f (sel m n) v in let e : Eq ℕ m zero = rfl in r");
    let f = decl(&c, "f");
    assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
}

/// `λ i j. e` at a cube whose elements are cubes. The inner λ's boundary, `sel ?n x ≡ x`, must wait for `n`, and the outer boundary evaluates the inner λ at the faces `i = 0` and `i = 1`. So the inner λ has a run of `check` of its own, and a metavariable stands for it there.
#[test]
fn the_inner_lambda_of_a_cube_in_a_cube_waits_for_its_own_boundary() {
    let c = run("abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev sel : ℕ → ℕ → ℕ
sel zero x = x
sel (suc n) x = suc x

abbrev Sq : ℕ → Type 0
Sq x = (i : 𝕀) → Path ℕ x x [ i = 0 ↦ λ j. x | i = 1 ↦ λ j. x ]

abbrev f : ℕ → ℕ
f x = let n : ℕ = _ in let s : Sq x = λ i j. sel n x in let q : Eq ℕ n zero = rfl in zero");
    let f = decl(&c, "f");
    assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
}

/// A written index of a call on a `mutual` sibling's field is checked at the index's type, and compared with the field's index at that type.
#[test]
fn a_siblings_written_index_is_compared_at_the_indexs_type() {
    let c = run("mutual
  data A1 : Type 0 where
    a0 : A1
    a1 : B1 zero → A1
  data B1 : ℕ → Type 0 where
    b0 : B1 zero
    b1 : A1 → B1 zero

abbrev mutual
  fA : A1 → ℕ
  fA a0 = zero
  fA (a1 y) = let k : ℕ = _ in let h : F (dbl k) = _ in let r : ℕ = fB h y in let e1 : Eq ℕ k (suc zero) = rfl in r
  fB : (n : ℕ) → B1 n → ℕ
  fB n b0 = zero
  fB n (b1 x) = fA x");
    let f = decl(&c, "fA");
    assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
}

/// A composition's tubes must be its cap where they start: `zero ≡ sel m zero (suc zero)` cannot be decided until `m` is, so a metavariable stands for the whole composition.
#[test]
fn a_composition_waits_until_its_tubes_meet_its_cap() {
    let c = run("data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev sel : ℕ → ℕ → ℕ → ℕ
sel zero x y = x
sel (suc m) x y = y

abbrev w : (P : Path ℕ zero zero → ℕ) → ℕ
w P = let m : ℕ = _ in let p : Path ℕ zero zero = λ i. hcom 0 1 (sel m zero (suc zero)) [ i = 0 ↦ _. zero | i = 1 ↦ _. zero ] in let u : Vec ℕ (sel m zero (P p)) = nil in let q : Eq ℕ m zero = rfl in zero");
    let w = decl(&c, "w");
    assert_eq!(w.status, Status::Admitted, "{:?}", w.errors);
}

/// What the two tests of V types below share.
const V_TYPES: &str = "\
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A C : Type 0) (f : A → C) (c : C) → Type 0
Fib A C f c = (a : A) × Path C (f a) c

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Path C x c)

abbrev Eqv : (A C : Type 0) → Type 0
Eqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))

abbrev sel : ℕ → ℕ → ℕ → ℕ
sel zero x y = x
sel (suc m) x y = y
";

/// `V_TYPES` followed by `text` is checked: `w` is admitted.
fn waits_and_is_admitted(text: &str) {
    let c = run(&format!("{V_TYPES}\n{text}"));
    let w = decl(&c, "w");
    assert_eq!(w.status, Status::Admitted, "{:?}", w.errors);
}

/// `vin`'s last premise, `e.0 a ≡ b` under `i = 0`, cannot be decided until `m` is, so a metavariable stands for the `vin`, and `u`'s type holds it rather than the unchecked `vin`.
#[test]
fn a_vin_waits_for_its_last_premise() {
    waits_and_is_admitted("abbrev w : (e : Eqv ℕ ℕ) (P : (i : 𝕀) → V i ℕ ℕ e → ℕ) (a : ℕ) (i : 𝕀) → ℕ
w e P a i = let m : ℕ = _ in let v : V i ℕ ℕ e = vin i a (sel m (e.0 a) (suc (e.0 a))) in let u : Vec ℕ (sel m zero (P i v)) = nil in let q : Eq ℕ m zero = rfl in zero");
}

/// The same for `vproj`: that the written equivalence `selE m e e'` is `v`'s type's `e` waits for `m`, and a metavariable stands for the `vproj` in `u`'s type.
#[test]
fn a_vproj_waits_for_its_equivalence() {
    waits_and_is_admitted("abbrev selE : ℕ → Eqv ℕ ℕ → Eqv ℕ ℕ → Eqv ℕ ℕ
selE zero x y = x
selE (suc m) x y = y

abbrev w : (e e' : Eqv ℕ ℕ) (i : 𝕀) (v : V i ℕ ℕ e) → ℕ
w e e' i v = let m : ℕ = _ in let b : ℕ = vproj i v (selE m e e') in let u : Vec ℕ (sel m zero b) = nil in let q : Eq ℕ m zero = rfl in zero");
}

/// `fixture` is the text of an accept fixture, whose `f` is admitted.
fn the_call_is_admitted(fixture: &'static str) {
    let c = check_fixture(fixture);
    let f = decl(&c, "f");
    assert_eq!(f.status, Status::Admitted, "{:?}", f.errors);
}

/// What is read off a call's argument goes into the pattern's term, with which that argument is compared, only fitted to the type of its place there. Put in as read, it made that comparison's right side ill typed.
#[test]
fn what_is_read_off_a_calls_argument_is_fitted_before_it_is_compared() {
    the_call_is_admitted(include_str!(
        "../../../../fixtures/surface/accept/clauses/AMemberOfACallUnderAPairUnderAConstructorWaitsForItsType.antt"
    ));
    the_call_is_admitted(include_str!(
        "../../../../fixtures/surface/accept/clauses/AMemberOfACallBesideAFixedFieldWaitsForItsType.antt"
    ));
    the_call_is_admitted(include_str!(
        "../../../../fixtures/surface/accept/clauses/AMemberOfACallIsAMetavariableWhereTheTypeIsNotYetAPair.antt"
    ));
}

/// The same for a component projected off an argument that is matched as a tuple.
#[test]
fn a_component_of_a_calls_tuple_is_fitted_before_it_is_compared() {
    the_call_is_admitted(include_str!(
        "../../../../fixtures/surface/accept/clauses/AComponentOfACallsTupleWaitsForItsType.antt"
    ));
}

/// A position is compared with the hypothesis's term at the type that the hypothesis's own earlier terms give it, and the call's argument is fitted to that type first. Compared at the type over the call's own terms, the hypothesis's term was ill typed while a blank was open. In both texts the earlier position is one that a match on `refl` fixed by a definition, which is read at what the call supplies, as fitted.
#[test]
fn a_position_is_compared_at_the_type_that_the_hypothesiss_instance_gives_it() {
    the_call_is_admitted(include_str!(
