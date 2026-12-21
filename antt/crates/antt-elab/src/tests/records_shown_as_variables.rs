// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A solved metavariable whose solution is the record of one variable's projections is shown as that variable (spec §5.2).
//!
//! In each text a function takes a record `u` and then something whose type names `u` through its projections alone. A call in a BODY leaves `u`
//! blank. So the blank is met through a projection, is split into its fields, and each field is solved by a projection of the variable.

use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_terms::syntax::{Tm, TmId};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i. f (p i)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

data At (A : Type 0) (a : A) : Type 0 where
  at : At A a

P : ℕ → Type 0
P n = ℕ

record M : Type 1 where
  car : Type 0
  op : car → car → car
  one : car

data H (A : Type 0) (op : A → A → A) (one : A) : Type 0 where
  mk : H A op one

abbrev Heap : M → Type 0
Heap u = H u.car u.op u.one

put : (u : M) → Heap u → ℕ
put u h = zero

abbrev Both : ℕ × ℕ → Type 0
Both u = At ℕ u.0 × At ℕ u.1

pair : (u : ℕ × ℕ) → Both u → ℕ
pair u h = zero


first : (u : M) (h : Heap u) → P (put u h) → ℕ
first u h p = zero

both : (u : ℕ × ℕ) (h : Both u) → P (pair u h) → ℕ
both u h p = zero

";

fn check(text: &str) -> Checked {
    check_within(text, u64::MAX)
}

/// [`check`], under a step limit of `steps` if that is less than antt's own.
fn check_within(text: &str, steps: u64) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::under(limits.with_max_steps(steps.min(limits.max_steps)))
        };
        check_file_with(&src, options)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The type of `name`'s one goal, as stated.
fn goal(c: &Checked, name: &str) -> String {
    let [goal] = &decl(c, name).goals[..] else {
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
    };
    goal.goal.as_ref().expect("a type").glued.clone()
}

#[track_caller]
fn admitted(c: &Checked, name: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
}

/// Bare projections in the hypothesis's type, and an `abbrev` on both sides, which must be unfolded since it need not be injective.
#[test]
fn a_blank_found_through_its_projections_is_shown_as_the_variable() {
    let c = check(
        "bare : (w : M) (h : H w.car w.op w.one) → ℕ
bare w h = first _ h ?

folded : (w : M) (h : Heap w) → ℕ
folded w h = first _ h ?
",
    );
    assert_eq!(goal(&c, "bare"), "P (put w h)");
    assert_eq!(goal(&c, "folded"), "P (put w h)");
}

/// η holds at every record type: one with no name, `×`, a record of records, a record with a path for a field. And under whatever the
/// telescope binds: a dimension, the proof of a face.
#[test]
fn at_every_record_type_and_under_every_binder() {
    let c = check(
        "abbrev K : record { x : ℕ; y : ℕ } → Type 0
K u = At ℕ u.x × At ℕ u.y
k : (u : record { x : ℕ; y : ℕ }) (h : K u) → At (record { x : ℕ; y : ℕ }) u → ℕ
k u h p = zero
no-name : (r : record { x : ℕ; y : ℕ }) (h : K r) → ℕ
no-name r h = k _ h ?

product : (r : ℕ × ℕ) (h : Both r) → ℕ
product r h = both _ h ?

record In : Type 0 where
  a : ℕ
  b : ℕ
record Out : Type 0 where
  i : In
  c : ℕ
abbrev N : Out → Type 0
N u = (At ℕ u.i.a × At ℕ u.i.b) × At ℕ u.c
n : (u : Out) (h : N u) → At Out u → ℕ
n u h p = zero
nested : (r : Out) (h : N r) → ℕ
nested r h = n _ h ?

record Loop : Type 0 where
  a : ℕ
  p : a ≡ a
abbrev Lp : Loop → Type 0
Lp u = At ℕ u.a × At (u.a ≡ u.a) u.p
l : (u : Loop) (h : Lp u) → At Loop u → ℕ
l u h p = zero
a-path : (r : Loop) (h : Lp r) → ℕ
a-path r h = l _ h ?

a-dimension : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → ℕ
a-dimension r h i = both _ h ?

a-face : (r : ℕ × ℕ) (h : Both r) (i : 𝕀) → [ i = 0 ] → ℕ
a-face r h i = [ i = 0 ↦ both _ h ? ]
",
    );
    assert_eq!(goal(&c, "no-name"), "At record {x : ℕ; y : ℕ} r");
    assert_eq!(goal(&c, "product"), "P (pair r h)");
    assert_eq!(goal(&c, "nested"), "At Out r");
    assert_eq!(goal(&c, "a-path"), "At Loop r");
    assert_eq!(goal(&c, "a-dimension"), "P (pair r h)");
    assert_eq!(goal(&c, "a-face"), "P (pair r h)");
}

/// A field at a record type with no field is filled with `record {}`, whatever stands in the other fields. That is `r.u` by the same η.
#[test]
fn a_field_whose_type_has_one_element_says_nothing_against_it() {
    let c = check(
        "record WithUnit : Type 0 where
  a : ℕ
  u : record {}
abbrev W : WithUnit → Type 0
W u = At ℕ u.a
f : (u : WithUnit) (h : W u) → At WithUnit u → ℕ
f u h p = zero
t : (r : WithUnit) (h : W r) → ℕ
t r h = f _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At WithUnit r");
}

/// A projection goes by the field's name. So the literal reads as the record of `w`'s projections where `w` is of a richer record type, and where it is
/// of the same record type at another parameter, which no field's type mentions. In both `w` is no element of the blank's type: its declared
/// type and the blank's are two trees. At the same parameter they are one.
#[test]
fn a_variable_of_another_type_is_not_shown_for_the_record() {
    let c = check(
        "record Richer : Type 1 where
  car : Type 0
  op : car → car → car
  one : car
  more : car

richer : (w : Richer) (h : H w.car w.op w.one) → ℕ
richer w h = first _ h ?

record Ph (A : Type 0) : Type 0 where
  n : ℕ
  m : ℕ
abbrev K : Ph ℕ → Type 0
K u = At ℕ u.n × At ℕ u.m
k : (u : Ph ℕ) (h : K u) → At (Ph ℕ) u → ℕ
k u h p = zero
phantom : (w : Ph (ℕ → ℕ)) (h : At ℕ w.n × At ℕ w.m) → ℕ
phantom w h = k _ h ?

the-same : (w : Ph ℕ) (h : At ℕ w.n × At ℕ w.m) → ℕ
the-same w h = k _ h ?
",
    );
    assert_eq!(
        goal(&c, "richer"),
        "P (put record {car = w.car; op = w.op; one = w.one} h)"
    );
    assert_eq!(goal(&c, "phantom"), "At (Ph ℕ) record {n = w.n; m = w.m}");
    assert_eq!(goal(&c, "the-same"), "At (Ph ℕ) w");
}

/// The variable's declared type stands under the binders before it, and the blank's under all of them: here both mention `A`, which is bound first,
/// and `w` is followed by two more.
#[test]
fn the_two_types_may_mention_an_earlier_binder() {
    let c = check(
        "f : (A : Type 0) (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
f A u h p = zero
t : (A : Type 0) (w : A × A) (n : ℕ) (h : At A w.0 × At A w.1) → ℕ
t A w n h = f A _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At (A × A) w");
}

/// What is solved is filled in before the two types are held together: in the first text the blank's type is `?A × ?A`, and in the second its closed type
/// ends in a solved metavariable past the telescope. And a line of the context is filled in as the goal is.
#[test]
fn the_two_types_and_a_goals_lines_are_filled_in() {
    let c = check(
        "poly : {A : Type 0} (u : A × A) (h : At A u.0 × At A u.1) → At (A × A) u → ℕ
poly u h p = zero

a-solved-blank-in-the-type : (r : ℕ × ℕ) (h : At ℕ r.0 × At ℕ r.1) → ℕ
a-solved-blank-in-the-type r h = poly _ h ?

past-the-telescope : (k : ℕ × ℕ) (h : (n : ℕ) → Both k) → ℕ
past-the-telescope k h = let u : _ = _ in let a : At (ℕ → ℕ × ℕ) u = at in let g : (n : ℕ) → Both (u n) = h in let z : ℕ → At (ℕ → ℕ × ℕ) u = λ u. ? in zero

a-line : (r : ℕ × ℕ) (h : Both r) → ℕ
a-line r h = let q : At ℕ (pair _ h) = at in both r h ?
",
    );
    assert_eq!(goal(&c, "a-solved-blank-in-the-type"), "At (ℕ × ℕ) r");
    assert_eq!(goal(&c, "past-the-telescope"), "At (ℕ → ℕ × ℕ) (λ x. k)");
    let d = decl(&c, "a-line");
    let entry = (d.goals[0].context.iter())
        .find(|e| e.name == "q")
        .expect("a line");
    assert_eq!(entry.ty.as_ref().expect("a type").glued, "At ℕ (pair r h)");
}

/// One variable, and each field its own projection.
#[test]
fn two_variables_or_other_fields_are_no_record_of_projections() {
    let c = check(
        "two : (r s : ℕ × ℕ) (h : At ℕ r.0 × At ℕ s.1) → ℕ
two r s h = both _ h ?

swapped : (r : ℕ × ℕ) (h : At ℕ r.1 × At ℕ r.0) → ℕ
swapped r h = both _ h ?
",
    );
    assert_eq!(goal(&c, "two"), "P (pair (r.0, s.1) h)");
    assert_eq!(goal(&c, "swapped"), "P (pair (r.1, r.0) h)");
}

/// Only a variable is shown for its record. An application is not, be it of a variable of the context to a constant, to a dimension, or to
/// a binder of the solution's own (`λ x. r x`, which would want Π's η as well).
#[test]
fn an_application_is_not_shown_for_the_record() {
    let c = check(
        "to-a-constant : (f : ℕ → M) (h : Heap (f zero)) → ℕ
to-a-constant f h = first _ h ?

to-a-dimension : (r : ℕ × ℕ) (q : r ≡ r) (h : (i : 𝕀) → Both (q i)) (i : 𝕀) → ℕ
to-a-dimension r q h i = both _ (h i) ?

abbrev Each : (ℕ → ℕ × ℕ) → Type 0
Each u = (n : ℕ) → At ℕ (u n).0 × At ℕ (u n).1
each : (u : ℕ → ℕ × ℕ) (h : Each u) → At (ℕ → ℕ × ℕ) u → ℕ
each u h p = zero
to-its-own-binder : (r : ℕ → ℕ × ℕ) (h : Each r) → ℕ
to-its-own-binder r h = each _ h ?
",
    );
    assert_eq!(
        goal(&c, "to-a-constant"),
        "P (put record {car = (f 0).car; op = (f 0).op; one = (f 0).one} h)"
    );
    assert_eq!(
        goal(&c, "to-a-dimension"),
        "P (pair ((q i).0, (q i).1) (h i))"
    );
    assert_eq!(
        goal(&c, "to-its-own-binder"),
        "At (ℕ → ℕ × ℕ) (λ x. ((r x).0, (r x).1))"
    );
}

/// A refusal writes the record of a term's projections as the term, where its other side has the same call of that term.
#[test]
fn a_refusal_spells_a_record_as_its_other_side_does() {
    let c = check(
        "data E (n : ℕ) : Type 0 where
  e : E n

two : (u v : M) → Heap u → Heap v → ℕ → ℕ
two u v h k n = n

law : (u v : M) (h : Heap u) (k : Heap v) → E (two u v h k zero)
law u v h k = e

t : (f : ℕ → M) (h : Heap (f zero)) (k : Heap (f (suc zero))) → E (two (f zero) (f (suc zero)) h k (suc zero))
t f h k = law _ _ h k

rich : (f : ℕ → (ℕ × ℕ × ℕ)) (h : Both ((f zero).0, (f zero).1)) → E (pair ((f zero).0, (f zero).1) h) → ℕ
rich f h x = x
",
    );
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let both =
        "expected type `E (two (f 0) (f 1) h k 1)`, but this has type `E (two (f 0) (f 1) h k 0)`";
    assert!(said("t").contains(both), "{}", said("t"));
    let kept = "`E (pair ((f 0).0, (f 0).1) h)`";
    assert!(said("rich").contains(kept), "{}", said("rich"));
}

/// The variable may be one that the solution binds itself, past the blank's telescope: a blank of a function type that was met applied.
#[test]
fn the_variable_may_be_a_binder_of_the_solution() {
    let c = check(
        "abbrev Each : (ℕ × ℕ → ℕ × ℕ) → Type 0
Each u = (p : ℕ × ℕ) → At ℕ (u p).0 × At ℕ (u p).1
each : (u : ℕ × ℕ → ℕ × ℕ) (h : Each u) → At (ℕ × ℕ → ℕ × ℕ) u → ℕ
each u h p = zero
t : (h : (p : ℕ × ℕ) → At ℕ p.0 × At ℕ p.1) → ℕ
t h = each _ h ?
",
    );
    assert_eq!(goal(&c, "t"), "At (ℕ × ℕ → ℕ × ℕ) (λ x. x)");
}

/// A goal is recorded when its hole is met, and the solutions are judged when the task ends. The blank is solved before the hole is met, or after
/// it; or it is a second blank, which a comparison with the first one solves; or the declaration is refused after the hole.
#[test]
fn a_goal_is_filled_in_with_the_variable_whenever_the_blank_was_solved() {
    let c = check(
        "before : (w : M) (h : Heap w) → ℕ
before w h = first _ h ?

last : (u : M) → P (put u mk) → Heap u → ℕ
last u p h = zero
after : (w : M) (h : Heap w) → ℕ
after w h = last _ ? h

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a
Q : ℕ × ℕ → Type 0
Q u = ℕ
two : (u v : ℕ × ℕ) → Both u → Eq (ℕ × ℕ) u v → Q v → ℕ
two u v h e q = zero
second : (z : ℕ) (r : ℕ × ℕ) (h : Both r) → ℕ
second z r h = two _ _ h rfl ?

refused : (w : M) (h : Heap w) → ℕ
refused w h = first _ h ? zero
",
    );
    assert_eq!(goal(&c, "before"), "P (put w h)");
    assert_eq!(goal(&c, "after"), "P (put w mk)");
    assert_eq!(goal(&c, "second"), "Q r");
    assert_eq!(goal(&c, "refused"), "P (put w h)");
