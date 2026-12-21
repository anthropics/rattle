// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Determinedness of implicit arguments at the declaration (spec §4.11; `elab::determined`): a
//! signature may have an implicit binder that no later explicit argument's type nor the result type
//! determines; what is determined is
//! classified (by arguments / by the result only) and the classification reaches the report of
//! an application left unsolved in synthesized position (§5.4). Each test argues its verdict from
//! what the unifier (s5 §5.3, §5.9) can do at a use.

use crate::elab::determined::{How, Told};
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, DeclReport, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn decl(c: &Checked, n: &str) -> DeclReport {
    c.decls
        .iter()
        .find(|d| d.name == n)
        .unwrap_or_else(|| panic!("no declaration {n}: {:?}", c.decls))
        .clone()
}

/// determined by arguments, whatever position tells it ([`hows`] drops that, [`told_by`] gives it)
const BY_ARGUMENTS: How = How::ByArguments(Told::BY_NONE);

/// how each telescope position of the admitted global `n` was classified
fn hows(c: &Checked, n: &str) -> Vec<Option<How>> {
    let row = c
        .table
        .rows()
        .map(|(_, g)| g)
        .find(|g| g.name == n)
        .unwrap_or_else(|| panic!("no global {n}"));
    // (whatever position is recorded is a later, explicit position of this telescope)
    for (k, told) in told_by(c, n).iter().enumerate() {
        let explicit = |j: &usize| row.telescope.get(*j).is_some_and(Option::is_none);
        assert!(
            told.iter().all(explicit),
            "{n}: position {k} told by {told:?}"
        );
    }
    let class = |how: How| match how {
        How::ByArguments(_) => BY_ARGUMENTS,
        How::ByResult => how,
    };
    Vec::from_iter(row.determined.iter().map(|how| how.map(class)))
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
";

/// the implicit binders of the admitted `n` that its signature does not determine, with a space between them
fn left_open(c: &Checked, n: &str) -> String {
    let d = decl(c, n);
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    let row = (c
        .table
        .rows()
        .map(|(_, g)| g)
        .filter(|g| g.name == n)
        .last())
    .expect("a global");
    let open = (row.telescope.iter().zip(&row.determined))
        .filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
    Vec::from_iter(open.map(|x| x.shown().to_string())).join(" ")
}

#[track_caller]
fn undetermined(src: &str, name: &'static str, told: &str) {
    assert_eq!(with(src, move |c| left_open(c, name)), told);
}

#[test]
fn implicits_in_pattern_position_of_later_arguments_are_determined_by_arguments() {
    let src = format!(
        "{PRE}
abbrev id {{ℓ}} : {{A : Type ℓ}} → A → A
id x = x

abbrev hd : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
hd (cons x r) = x

abbrev compose : {{A B C : Type 0}} → (B → C) → (A → B) → A → C
compose g f x = g (f x)
"
    );
    let (id, hd, compose, hs) = with(&src, |c| {
        (
            decl(c, "id"),
            decl(c, "hd"),
            decl(c, "compose"),
            (hows(c, "id"), hows(c, "hd"), hows(c, "compose")),
        )
    });
    for d in [&id, &hd, &compose] {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    let a = Some(BY_ARGUMENTS);
    assert_eq!(hs.0, vec![a, None]);
    assert_eq!(hs.1, vec![a, a, None]);
    assert_eq!(hs.2, vec![a, a, a, None, None, None]);
}

/// An implicit occurring nowhere later is rejected AT THE DECLARATION (principle 2), not left to
/// fail at each use.
#[test]
fn an_implicit_occurring_nowhere_is_rejected_at_the_declaration() {
    undetermined(
        &format!("{PRE}\nabbrev phantom : {{A : Type 0}} → ℕ → ℕ\nphantom n = n\n"),
        "phantom",
        "{A}",
    );
}

/// Definitions are unfolded: `Path A a b` is the extension type whose boundary names `a` and
/// `b`, so `{a b}` in `sym` are determined by the path argument (the boundary's faces
/// are about the type's own dimension, which never blocks a solution); in `rfl` they occur
/// in the result type only.
#[test]
fn aliases_count_through_their_bodies_and_result_only_implicits_are_classified() {
    let src = format!(
        "pub {PRE}
abbrev pub rfl : {{A : Type 0}} {{a : A}} → Path A a a
rfl = λ {{a}} i. a

abbrev pub sym : {{A : Type 0}} {{a b : A}} → Path A a b → Path A b a
sym {{a}} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev pub «use» : Path ℕ zero zero
«use» = sym rfl
"
    );
    let (rfl, sym, use_, hs) = with(&src, |c| {
        (
            decl(c, "rfl"),
            decl(c, "sym"),
            decl(c, "use"),
            (hows(c, "rfl"), hows(c, "sym")),
        )
    });
    assert_eq!(rfl.status, Status::Admitted, "{rfl:?}");
    assert_eq!(sym.status, Status::Admitted, "{sym:?}");
    assert_eq!(hs.0, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert_eq!(
        hs.1,
        vec![
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            None
        ]
    );
    // `rfl` stands where `sym`'s argument is CHECKED against `Path ?A ?a ?b` once those are
    // known from the expected type: everything is solved
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
}

/// §5.4: a result-determined implicit of an application whose type is only synthesized (here:
/// the argument of `const` at a position whose type is itself a metavariable) ends unsolved, and
/// the report says why and what edit decides it.
#[test]
fn a_result_determined_implicit_in_synthesized_position_is_reported_as_such() {
    let src = format!(
        "{PRE}
abbrev rfl : {{A : Type 0}} {{a : A}} → Path A a a
rfl = λ {{a}} i. a

abbrev const : {{A B : Type 0}} → A → B → A
const a b = a

abbrev l : ℕ
l = const zero rfl
"
    );
    let l = with(&src, |c| decl(c, "l"));
    assert_eq!(l.status, Status::Unsolved, "{l:?}");
    let a = l
        .obligations
        .iter()
        .find(|u| u.origin.describe.contains("{a} of `rfl`"))
        .unwrap_or_else(|| panic!("{l:?}"));
    assert!(
        a.note
            .as_deref()
            .is_some_and(|h| h.contains("determined only by the result type of `rfl`")),
        "{a:?}"
    );
}

/// `n + zero` does not reduce: `n` is the scrutinee of the stuck eliminator, and at a use the
/// elimination waits for `?n` instead of determining it (spec §4.11's own example) — rejected.
/// `zero + n` reduces to `n`: determined.
#[test]
fn the_scrutinee_of_a_stuck_eliminator_is_not_a_pattern() {
    undetermined(
        &format!("{PRE}\nabbrev f : {{n : ℕ}} → Vec ℕ (n + zero) → ℕ\nf xs = zero\n"),
        "f",
        "{n}",
    );
    let g = with(
        &format!("{PRE}\nabbrev g : {{n : ℕ}} → Vec ℕ (zero + n) → ℕ\ng xs = zero\n"),
        |c| decl(c, "g"),
    );
    assert_eq!(g.status, Status::Admitted, "{g:?}");
}

/// In `n + n` the second `n` stands under the eliminator stuck on the first.
#[test]
fn an_implicit_under_an_eliminator_that_is_stuck_on_an_implicit_is_not_determined() {
    let src = format!("{PRE}\nabbrev d : {{n : ℕ}} → Vec ℕ (n + n) → ℕ\nd xs = zero\n");
    undetermined(&src, "d", "{n}");
    // (two implicits of one name: only the result type determines the block's, so it is not known where the argument's type is read)
    undetermined(
        &format!(
            "{PRE}
record Tag (n : ℕ) : Type 0 where
  tag : ℕ
abbrev idx : {{k : ℕ}} → Tag k → ℕ
idx {{k = k}} t = k
mod _ {{n : ℕ}} where
  abbrev alias : Tag n
  alias = record {{ tag = zero }}
  abbrev t1 : {{n : ℕ}} → Vec ℕ (idx alias + n) → Tag (idx alias)
  t1 xs = record {{ tag = zero }}
"
        ),
        "t1",
        "{n}",
    );
    undetermined(
        &format!(
            "{PRE}
abbrev e : {{n m : ℕ}} → Vec ℕ (n + m) → ℕ
e xs = zero
"
        ),
        "e",
        "{n} {m}",
    );
}

/// An implicit applied to other implicits (`f x`, `f y` in cong's type) is a metavariable
/// applied to metavariables at a use, or, where earlier arguments have determined those,
/// to whatever terms the use has there — not a pattern: Agda's `cong` takes `f` explicitly for this
/// reason. Applied to a variable the type itself binds (`(x : A) → Path B (f x) (g x)` in
/// funext) it IS a pattern; and bare in the result's boundary it is result-determined — funext's
/// `{f g}` are both, hence by arguments.
#[test]
fn an_implicit_head_is_a_pattern_only_over_variables_the_type_binds() {
    undetermined(
        &format!(
            "{PRE}
abbrev cong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path A x y → Path B (f x) (f y)
cong {{f}} p = λ i. f (p i)
"
        ),
        "cong",
        // (`x` is known where the result type is read: the path before it determines it. A use may have any
        // term there, so `f x` is still no pattern)
        "{f}",
    );
    undetermined(
        &format!(
            "{PRE}
abbrev uncong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path B (f x) (f y) → Path A x y → ℕ
uncong p q = zero
"
        ),
        "uncong",
        "{f}",
    );
    let (d, h) = with(
        &format!(
            "{PRE}
abbrev funext : {{A B : Type 0}} {{f g : A → B}} → ((x : A) → Path B (f x) (g x)) → Path (A → B) f g
funext h = λ i x. h x i
"
        ),
        |c| (decl(c, "funext"), hows(c, "funext")),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(h[2], Some(BY_ARGUMENTS));
    assert_eq!(h[3], Some(BY_ARGUMENTS));
}

/// Per §4.11's list a BOUND VARIABLE is a rigid head, an explicit binder of the signature included
/// while it is only applied: `(P : A → Type 0) {a : A} → P a → …` determines `a` — as in Agda, and
/// as higher-order signatures need; a use whose `P` drops its argument leaves `a` to that use's
/// report (the one stated way an accepted implicit can fail, s4 §4.11).
#[test]
fn an_explicit_binder_applied_to_the_implicit_is_rigid() {
    let (ph, subst, join) = with(
        &format!(
            "{PRE}\nabbrev ph : (P : ℕ → Type 0) {{a : ℕ}} → P a → ℕ\nph P x = zero\n\nabbrev subst : {{A : Type 0}} (P : A → Type 0) {{a b : A}} → Path A a b → P a → P b\nsubst P p x = coe 0 1 (i. P (p i)) x\n\nabbrev join : (M : Type 0 → Type 0) {{A : Type 0}} → M (M A) → ((X : Type 0) → M (M X) → M X) → M A\njoin M {{A}} m j = j A m\n\nabbrev u : Vec (Vec ℕ zero) zero → Vec ℕ zero\nu v = join (λ X. Vec X zero) v (λ X w. nil)\n"
        ),
        |c| (decl(c, "ph"), decl(c, "subst"), decl(c, "u")),
    );
    assert_eq!(ph.status, Status::Admitted, "{ph:?}");
    assert_eq!(subst.status, Status::Admitted, "{subst:?}");
    assert_eq!(join.status, Status::Admitted, "{join:?}");
}

/// An implicit of record type met only through projections: the unifier splits such a
/// metavariable into one per field when a projection meets it (spec §5.2), recursively, so it is
/// determined iff every LEAF occurs projected in pattern position — `p.0` with `p.1` does, `p.0`
/// alone does not (the message names `p.1`), `p.0.0`, `p.0.1` and `p.1` do for a nested
/// pair — and at a use every field is inferred.
#[test]
fn a_record_typed_implicit_through_projections() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero
"
    );
    undetermined(
        &format!("{pre}\nabbrev half : {{p : ℕ × ℕ}} → IsZero p.0 → ℕ\nhalf z = zero\n"),
        "half",
        "{p}",
    );
    let (both, use_) = with(
        &format!(
            "{pre}\nabbrev both : {{p : ℕ × ℕ}} → IsZero p.0 → IsZero p.1 → ℕ\nboth z w = zero\n\nabbrev «use» : ℕ\n«use» = both isZero isZero\n"
        ),
        |c| (decl(c, "both"), decl(c, "use")),
    );
    assert_eq!(both.status, Status::Admitted, "{both:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    // a field met under a FURTHER projection: the field's metavariable is split in turn, so every
    // leaf reached is enough — and one leaf short is named
    let (nest, usen) = with(
        &format!(
            "{pre}\nabbrev nest : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.0.1 → IsZero p.1 → ℕ\nnest a b c = zero\n\nabbrev usen : ℕ\nusen = nest isZero isZero isZero\n"
        ),
        |c| (decl(c, "nest"), decl(c, "usen")),
    );
    assert_eq!(nest.status, Status::Admitted, "{nest:?}");
    assert_eq!(usen.status, Status::Admitted, "{usen:?}");
    undetermined(
        &format!(
            "{pre}\nabbrev nest2 : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.1 → ℕ\nnest2 a c = zero\n"
        ),
        "nest2",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev two : {{A : Type 0}} {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwo a b = zero\n"
        ),
        "two",
        "{A} {p} {q}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev twins : {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwins a b = zero\n"
        ),
        "twins",
        "{p} {q}",
    );
    undetermined(
        &format!(
            "{pre}\nG : ℕ → Type 0\nG n = ℕ\n\nabbrev known : {{f : ℕ → ℕ}} {{c : ℕ}} → G c → IsZero (f c) → ℕ\nknown a b = zero\n"
        ),
        "known",
        "{f} {c}",
    );
    // a nominal record's fields count the same way
    let (nom, usenom) = with(
        &format!(
            "{pre}\nrecord R : Type 0 where\n  fst : ℕ\n  snd : ℕ\n\nabbrev nom : {{r : R}} → IsZero r.fst → IsZero r.snd → ℕ\nnom a b = zero\n\nabbrev usenom : ℕ\nusenom = nom isZero isZero\n"
        ),
        |c| (decl(c, "nom"), decl(c, "usenom")),
    );
    assert_eq!(nom.status, Status::Admitted, "{nom:?}");
    assert_eq!(usenom.status, Status::Admitted, "{usenom:?}");
    // the fields are looked into only once a projection is met, and only where one leads: a
    // record type that is a large SHARED value (2^22 leaves as a tree) costs nothing when the
    // implicit occurs whole
    let started = super::OnCpu::start();
    let big = with(
        &format!(
            "{pre}\nabbrev Big : ℕ → Type 0\nBig zero = ℕ\nBig (suc n) = Big n × Big n\n\nabbrev twenty2 : ℕ\ntwenty2 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))\n\nabbrev bigWhole : {{p : Big twenty2}} → Path (Big twenty2) p p → ℕ\nbigWhole q = zero\n\nabbrev bigLeft : {{p : Big twenty2}} → IsZero p.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0 → ℕ\nbigLeft z = zero\n"
        ),
        |c| (decl(c, "bigWhole"), decl(c, "bigLeft")),
    );
    assert_eq!(big.0.status, Status::Admitted, "{:?}", big.0);
    // machine-independent: walking the 2²² leaves would cost steps in the millions; as built
    // the two declarations take about two hundred each (183 and 201)
    assert!(
        big.0.steps.elaboration < 2_000 && big.1.steps.elaboration < 2_000,
        "bigWhole {} / bigLeft {} elaboration steps: the field tree was walked",
        big.0.steps.elaboration,
        big.1.steps.elaboration
    );
    // one leaf of 2^22 reached: read in no time
    assert_eq!(big.1.status, Status::Admitted, "{:?}", big.1);
    assert!(
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // seconds flaked under load)
        started.elapsed() < std::time::Duration::from_secs(60),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
    // whole, it is a pattern like any other
    let d = with(
        &format!("{pre}\nabbrev whole : {{p : ℕ × ℕ}} → Path (ℕ × ℕ) p p → ℕ\nwhole q = zero\n"),
        |c| decl(c, "whole"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A record type with NO field — `Prim.Unit`, hereditarily a record of such, or a function into
/// one — has exactly one element up to η, so an implicit of that type is determined with no
/// occurrence at all (the unifier solves it outright); a unit FIELD of a
/// record-typed implicit no projection reaches is covered the same way, and a non-unit field
/// beside it is still named as missing.
#[test]
fn an_implicit_of_a_type_with_one_element_is_determined_vacuously() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

record Two : Type 0 where
  l : Unit {{0}}
  r : Unit {{0}}

record Wrap : Type 0 where
  h : ℕ → Unit {{0}}
"
    );
    let names = [
        "unit",
        "two",
        "fun",
        "wrap",
        "useUnit",
        "useTwo",
        "useFun",
        "useWrap",
        "beside",
        "useBeside",
    ];
    let ds = with(
        &format!(
            "{pre}
abbrev unit : {{u : Unit {{0}}}} → ℕ → ℕ
unit n = n

abbrev two : {{t : Two}} → ℕ
two = zero

abbrev fun : {{g : ℕ → Unit {{0}}}} → ℕ
fun = zero

abbrev wrap : {{w : Wrap × ℕ}} → IsZero w.1 → ℕ
wrap z = zero

abbrev useUnit : ℕ
useUnit = unit zero

abbrev useTwo : ℕ
useTwo = two

abbrev useFun : ℕ
useFun = fun

abbrev useWrap : ℕ
useWrap = wrap isZero

-- a unit field beside a field a projection determines
abbrev beside : {{p : ℕ × Unit {{0}}}} → IsZero p.0 → ℕ
beside z = zero

abbrev useBeside : ℕ
useBeside = beside isZero
"
        ),
        move |c| names.map(|n| decl(c, n)),
    );
    for d in &ds {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert!(d.obligations.is_empty() && d.errors.is_empty(), "{d:?}");
    }
    // the non-unit component is still required: mentioned nowhere, the implicit is refused as
    // before; projected at its unit component only, the missing one is named
    undetermined(
        &format!(
            "{pre}
abbrev half : {{p : ℕ × Unit {{0}}}} → ℕ
half = zero
"
        ),
        "half",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}
data AtUnit : Unit {{0}} → Type 0 where
  at : (u : Unit {{0}}) → AtUnit u

abbrev half2 : {{p : ℕ × Unit {{0}}}} → AtUnit p.1 → ℕ
half2 a = zero
"
        ),
        "half2",
        "{p}",
    );
}

/// An implicit FUNCTION into a record type, met only projected after being applied to variables
/// the type binds (`(p y).0`, `(p y).1`): the unifier splits `?p` under its binder when the
/// projection meets it (`?p := λ y. (?p₀ y , ?p₁ y)`), so every leaf projected after pattern
/// arguments determines it — one leaf short does not, and an application to a non-variable is
/// still no pattern.
#[test]
fn a_function_into_a_record_projected_after_pattern_arguments() {
    let pre = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero
"
    );
    let (fr, use_) = with(
        &format!(
            "{pre}\nabbrev fr : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ((y : ℕ) → IsZero (p y).1) → ℕ\nfr a b = zero\n\nabbrev «use» : ℕ\n«use» = fr (λ y. isZero) (λ y. isZero)\n"
        ),
        |c| (decl(c, "fr"), decl(c, "use")),
    );
    assert_eq!(fr.status, Status::Admitted, "{fr:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    undetermined(
        &format!(
            "{pre}\nabbrev fr1 : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ℕ\nfr1 a = zero\n"
        ),
        "fr1",
        "{p}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev fr2 : {{p : ℕ → ℕ × ℕ}} → IsZero (p zero).0 → IsZero (p zero).1 → ℕ\nfr2 a b = zero\n"
        ),
        "fr2",
        "{p}",
    );
}

/// Principle 5 at the declaration: an occurrence only under a face about a dimension THE
/// SIGNATURE binds (`A [ i = 0 ↦ a ]` after `(i : 𝕀)`) never solves at a use, so it does not
/// determine; under the extension type's OWN dimension (`(i : 𝕀) → A [ i = 0 ↦ a ]` as one
/// argument) it does.
#[test]
fn a_face_about_the_signatures_own_dimension_does_not_determine() {
    undetermined(
        &format!("{PRE}\nabbrev cap : {{a : ℕ}} (i : 𝕀) → ℕ [ i = 0 ↦ a ] → ℕ\ncap i x = x\n"),
        "cap",
        "{a}",
    );
    let d = with(
        &format!(
            "{PRE}\nabbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ\nline l = l 1\n"
        ),
        |c| decl(c, "line"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// The declaration check promises what a use delivers: an implicit field determined by the
/// constructor's TARGET indices (`{n}` of `cons` through `Vec A (suc n)`, and through it the
/// inner `nil`'s `zero`) is solved at a use, because the elaborator compares the target's indices
/// with the expected type's itself (s4 §4.5 as built; the kernel repeats the comparison) — also
/// under the η-expansion of an under-applied constructor; and a constructor landing at the wrong
/// index is a mismatch located at the application, in the elaborator's words.
#[test]
fn an_implicit_field_determined_by_the_target_is_inferred_at_a_use() {
    let src = format!(
        "{PRE}
abbrev v1 : Vec ℕ (suc zero)
v1 = cons zero nil

abbrev mk : ℕ → Vec ℕ (suc zero)
mk = λ x. cons x nil

abbrev eta : Vec ℕ zero → Vec ℕ (suc zero)
eta = cons zero

abbrev bad : Vec ℕ zero
bad = cons zero nil
"
    );
    let (v1, mk, eta, bad) = with(&src, |c| {
        (decl(c, "v1"), decl(c, "mk"), decl(c, "eta"), decl(c, "bad"))
    });
    assert_eq!(v1.status, Status::Admitted, "{v1:?}");
    assert_eq!(mk.status, Status::Admitted, "{mk:?}");
    assert_eq!(eta.status, Status::Admitted, "{eta:?}");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert!(
        bad.errors[0]
            .message
            .finding()
            .contains("lands at index `1`"),
        "{bad:?}"
    );
    // (the type the message calls expected is given as data too, alone: the report's `expected`)
    assert_eq!(
        (
            bad.errors[0].expected().as_deref(),
            bad.errors[0].actual().as_deref(),
        ),
        (Some("Vec ℕ 0"), None)
    );
}

/// An implicit under a function defined by cases on an EXPLICIT argument of the signature does not
/// count (the conservative rule, chosen over an every-case refinement that proved to
/// need several side conditions to be sound): Agda-stdlib's
/// `take : {A} (m : ℕ) {n} → Vec A (m + n) → …` must take `n` explicitly, and the message says why;
/// likewise a type computed by cases on a flag, and an explicit binder whose application to the
/// implicit is then taken apart by cases (`dbl (P a)`: `P := suc` gives `suc (suc (dbl ?a))`).
#[test]
fn a_function_by_cases_on_an_explicit_argument_hides_the_implicit() {
    let pre = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev T : Bool → ℕ → Type 0
T true n = Vec ℕ n
T false n = Vec Bool n
"
    );
    undetermined(
        &format!(
            "{pre}\nabbrev take : {{A : Type 0}} (m : ℕ) {{n : ℕ}} → Vec A (m + n) → ℕ\ntake m xs = m\n"
        ),
        "take",
        "{n}",
    );
    undetermined(
        &format!("{pre}\nabbrev both : {{n : ℕ}} (b : Bool) → T b n → ℕ\nboth b t = zero\n"),
        "both",
        "{n}",
    );
    undetermined(
        &format!("{pre}\nabbrev g : (P : ℕ → ℕ) {{a : ℕ}} → Vec ℕ (dbl (P a)) → ℕ\ng P v = zero\n"),
        "g",
        "{a}",
    );
    // the explicit spelling is the way out, and its uses solve nothing they should not
    let d = with(
        &format!(
            "{pre}\nabbrev takeE : {{A : Type 0}} (m n : ℕ) → Vec A (m + n) → ℕ\ntakeE m n xs = m\n\nabbrev u : Vec ℕ (suc (suc zero)) → ℕ\nu v = takeE (suc zero) (suc zero) v\n"
        ),
        |c| decl(c, "u"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// An eliminator stuck on an eliminator stuck on a variable the TYPE binds is as rigid as the
/// inner one (nothing a use does makes `k + j` compute when `k` is Π-bound inside the argument).
#[test]
fn a_nested_stuck_eliminator_on_inner_variables_is_rigid() {
    let d = with(
        &format!(
            "{PRE}
abbrev f : {{n : ℕ}} → ((k j : ℕ) → Vec ℕ ((k + j) + n)) → ℕ
f g = zero
"
        ),
        |c| decl(c, "f"),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A hypothesis in the telescope that can never hold does not excuse the implicits BEFORE it: they
/// are decided on what determines them up to there (nothing later exists for any use).
#[test]
fn an_implicit_before_a_dead_hypothesis_is_still_checked() {
    undetermined(
        &format!(
            "{PRE}
abbrev never : {{A : Type 0}} (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
never i = [ i = 0 ↦ [ ] ]
"
        ),
        "never",
        "{A}",
    );
}

/// The promise holds for a path given as a λ: the elaborator compares the λ's faces with the
/// path type's boundary itself (the kernel's premise, done first), so `{a b} → Path ℕ a b → …`
/// applied to `λ i. zero` solves `a` and `b`; likewise a term checked into a cubical subtype
/// against its faces. A λ with a wrong endpoint is `BoundaryMismatch` at the λ's body.
#[test]
fn a_lambda_into_a_path_type_determines_the_endpoints() {
    let src = format!(
        "{PRE}
abbrev ends : {{a b : ℕ}} → Path ℕ a b → ℕ
ends {{a}} p = a

abbrev u : ℕ
u = ends (λ i. zero)

abbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ
line l = l 1

abbrev v : ℕ
v = line (λ i. suc zero)

abbrev wrong : Path ℕ zero (suc zero)
wrong = λ i. zero
"
    );
    let (u, v, wrong) = with(&src, |c| (decl(c, "u"), decl(c, "v"), decl(c, "wrong")));
    assert_eq!(u.status, Status::Admitted, "{u:?}");
    assert_eq!(v.status, Status::Admitted, "{v:?}");
    assert_eq!(wrong.status, Status::Rejected, "{wrong:?}");
    assert_eq!(wrong.errors[0].kind, EK::BoundaryMismatch, "{wrong:?}");
}

/// A definition applied to arguments that mention no implicit is never unfolded by the check (it
/// is closed: nothing inside can mention one): a `2^16`-sized index costs nothing at the
/// declaration, with or without implicits around it, for definitions and constructors alike.
#[test]
fn closed_subterms_are_not_unfolded() {
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev exp2 : ℕ → ℕ
exp2 zero = suc zero
exp2 (suc n) = dbl (exp2 n)

abbrev sixteen : ℕ
sixteen = dbl (dbl (dbl (dbl (suc zero))))

data Big : Type 1 where
  mkBig : {{A : Type 0}} → A → Vec ℕ (exp2 sixteen) → Big

abbrev big : {{A : Type 0}} → Vec ℕ (exp2 sixteen) → A → A
big v a = a
"
    );
    let started = super::OnCpu::start();
    let (d, b) = with(&src, |c| (decl(c, "Big"), decl(c, "big")));
    // machine-independent: unfolding `exp2 sixteen` would cost tens of thousands of steps (a
    // numeral of 65,536); as built the two take a few dozen (22 and 35)
    assert!(
        d.steps.elaboration < 5_000 && b.steps.elaboration < 5_000,
        "Big {} / big {} elaboration steps: the closed application was unfolded",
        d.steps.elaboration,
        b.steps.elaboration
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    assert!(
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // seconds flaked under load)
        started.elapsed() < std::time::Duration::from_secs(60),
        "[needs a calm machine] took {:?}",
        started.elapsed()
    );
}

/// A definition whose arguments mention an implicit is unfolded only as deep as
/// some pass needs — the telescope is examined with at most 1, 2, 4, 8 unfoldings along any
/// path, then unbounded, and the first pass whose answer more unfolding cannot change decides
/// (every pass over the same telescope values; in a bounded pass each scan stops after 25 k steps of
/// its own). So an EXPENSIVE
/// unfolding standing before the argument that determines the implicit cheaply is never made
/// (the seplogic port's `{A B} (h : X ⟶ A ×ᵒ B) (f : X ⟶ A) (g : X ⟶ B)`: 8 GiB of
/// instance proofs would be unfolded before `f` is reached), and binder order does not decide the
/// cost: `wide` (`D11 A.car` first — eleven nested definitions, 2¹¹ leaves once unfolded, no two
/// alike, each holding `A` only under a projection, so no leaf settles the record-typed `A` and the
/// unbounded walk opens them all: 30.7 k steps against `narrow`'s 37) costs a few dozen, like
/// `narrow` (`Boxed A` first, which settles `A` whole at once).
/// `deeper` needs two unfoldings (`Wrap (Wrap A)`), so the first pass cuts and the second
/// classifies it; `lost`'s implicit vanishes five definitions deep (`K A = ℕ`): the
/// passes cut until one opens `K`, finds nothing, and rejects it.
#[test]
fn definitions_are_unfolded_only_as_deep_as_determinedness_needs() {
    let src = format!(
        "{PRE}
abbrev D0 : Type 0 → Type 0
D0 X = X
abbrev D1 : Type 0 → Type 0
D1 X = (x : D0 X) × D0 (X × ℕ)
abbrev D2 : Type 0 → Type 0
D2 X = (x : D1 X) × D1 (X × ℕ)
abbrev D3 : Type 0 → Type 0
D3 X = (x : D2 X) × D2 (X × ℕ)
abbrev D4 : Type 0 → Type 0
D4 X = (x : D3 X) × D3 (X × ℕ)
abbrev D5 : Type 0 → Type 0
D5 X = (x : D4 X) × D4 (X × ℕ)
abbrev D6 : Type 0 → Type 0
D6 X = (x : D5 X) × D5 (X × ℕ)
abbrev D7 : Type 0 → Type 0
D7 X = (x : D6 X) × D6 (X × ℕ)
abbrev D8 : Type 0 → Type 0
D8 X = (x : D7 X) × D7 (X × ℕ)
abbrev D9 : Type 0 → Type 0
D9 X = (x : D8 X) × D8 (X × ℕ)
abbrev D10 : Type 0 → Type 0
D10 X = (x : D9 X) × D9 (X × ℕ)
abbrev D11 : Type 0 → Type 0
D11 X = (x : D10 X) × D10 (X × ℕ)

record Bund : Type 1 where
  car : Type 0
  pt : car

record Boxed (A : Bund) : Type 0 where
  unbox : A.car

abbrev wide : {{A : Bund}} → D11 A.car → Boxed A → ℕ
wide r b = zero

abbrev narrow : {{A : Bund}} → Boxed A → D11 A.car → ℕ
narrow b r = zero

abbrev Wrap : Type 0 → Type 0
Wrap X = (x : X) × ℕ

abbrev deeper : {{A : Type 0}} → Wrap (Wrap A) → A
deeper w = w.0.0

abbrev K : Type 0 → Type 0
K X = ℕ

abbrev lost : {{A : Type 0}} → Wrap (Wrap (Wrap (Wrap (K A)))) → ℕ
lost w = zero

abbrev Ent : Type 0 → Type 0 → Type 0
Ent P Q = P → Q

abbrev byResult : {{A : Bund}} → Ent (D11 A.car) (Boxed A)
byResult {{A}} d = record {{ unbox = A.pt }}

record RelW (A : Bund) (r : A.car → A.car → Type 0) : Type 0 where
  rel : r A.pt A.pt

abbrev mixed : {{A : Bund}} {{r : A.car → A.car → Type 0}} → Boxed A → D11 A.car → r A.pt A.pt → RelW A r
mixed {{A}} {{r}} b d p = record {{ rel = p }}
"
    );
    let (wide, narrow, deeper, by_result, mixed, hs) = with(&src, |c| {
        (
            decl(c, "wide"),
            decl(c, "narrow"),
            decl(c, "deeper"),
            decl(c, "byResult"),
            decl(c, "mixed"),
            (
                hows(c, "wide"),
                hows(c, "narrow"),
                hows(c, "deeper"),
                hows(c, "byResult"),
                hows(c, "mixed"),
            ),
        )
    });
    for d in [&wide, &narrow, &deeper] {
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
    let a = Some(BY_ARGUMENTS);
    assert_eq!(hs.0, vec![a, None, None]);
    assert_eq!(hs.1, vec![a, None, None]);
    // `deeper`: pass 1 opens the outer `Wrap`, keeps `Wrap A` and finds `A` by the result (the type
    // `A`); the kept application, read back, mentions `A`, so pass 1 may not decide and pass 2 finds
    // `A` by ARGUMENTS — the guard that the read-back and its index do find a mention
    assert_eq!(hs.2, vec![a, None]);
    // binder order no longer decides the cost: both a few dozen steps (the unbounded walk alone
    // spends 30.7 k on `wide`'s `D11 A.car`)
    let (w, n) = (wide.steps.elaboration, narrow.steps.elaboration);
    assert!(w < 2_000 && n < 2_000, "wide {w}, narrow {n}");
    assert!(w.abs_diff(n) < 200, "wide {w}, narrow {n}");
    // determined by the RESULT alone: `Ent` unfolds to a Π whose domain `D11 A.car` is walked
    // as a result position, so no argument scan exists to upgrade `A` — pass 1 opens `D11` one
    // deep, leaves the rest folded (a cut, not in an argument), finds `A` under `Boxed`, decides
    assert_eq!(by_result.status, Status::Admitted, "{by_result:?}");
    assert_eq!(hs.3, vec![Some(How::ByResult)]);
    let b = by_result.steps.elaboration;
    assert!(b < 3_000, "byResult {b}");
    // `A` by arguments (`Boxed A`), `r` by the result only (`r A.pt A.pt` in an argument is
    // no pattern — `A.pt` is not a variable the type binds); the dear argument `D11 A.car`
    // mentions `A` alone, so what pass 1 leaves folded of it cannot hold `r`, and pass 1
    // decides — before the declined application was read for WHICH implicits it mentions, the
    // passes ran on to the unbounded one for it (a math library's `{r}` sections over
    // multiset membership: 13.7 M steps a signature)
    assert_eq!(mixed.status, Status::Admitted, "{mixed:?}");
    assert_eq!(
        hs.4,
        vec![Some(BY_ARGUMENTS), Some(How::ByResult), None, None, None]
    );
    let m = mixed.steps.elaboration;
    assert!(m < 4_000, "mixed {m}");
    undetermined(&src, "lost", "{A}");
}

/// The allowance, per scan: a binder that is dear to walk and cannot be cut (a
/// function by clauses computing a 2¹⁴-leaf type over the record-typed implicit's projection, so
/// no leaf settles it) written BEFORE the binder that settles the implicit one alias deep. The old
/// walk examined the dear binder whole first (115 k steps); a bounded pass whose allowance were
/// charged per PASS would die in it and never reach the cheap binder, every pass (215 k); charged
/// per scan, pass 1 stops the dear scan at 25 k, walks on, settles at `Wrap (Boxed A)` and
/// decides. With the cheap binder two aliases deep it is pass 2
/// that settles, after one more stopped scan.
#[test]
fn a_dear_scan_is_stopped_at_its_allowance_and_the_pass_walks_on() {
    let src = format!(
        "{PRE}
record Bund : Type 1 where
  car : Type 0
  pt : car

record Boxed (A : Bund) : Type 0 where
  unbox : A.car

abbrev Wrap : Type 0 → Type 0
Wrap X = (x : X) × ℕ

abbrev fourteen : ℕ
fourteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))

abbrev T : ℕ → Type 0 → Type 0
T zero X = X
T (suc n) X = (x : T n X) × T n (X × ℕ)

abbrev dearThenCheap : {{A : Bund}} → T fourteen A.car → Wrap (Boxed A) → ℕ
dearThenCheap t w = zero

abbrev dearThenCheap2 : {{A : Bund}} → T fourteen A.car → Wrap (Wrap (Boxed A)) → ℕ
dearThenCheap2 t w = zero
"
    );
    let (a, b, hs) = with(&src, |c| {
        (
            decl(c, "dearThenCheap"),
            decl(c, "dearThenCheap2"),
            (hows(c, "dearThenCheap"), hows(c, "dearThenCheap2")),
        )
    });
    assert_eq!(a.status, Status::Admitted, "{a:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    let by_args = vec![Some(BY_ARGUMENTS), None, None];
    assert_eq!(hs.0, by_args);
    assert_eq!(hs.1, by_args);
    // one stopped scan (≈25 k) and a settlement; two for the second — against 115 k for the old
    // walk and 215 k were the allowance the pass's rather than the scan's
    assert!(
        a.steps.elaboration < 40_000,
        "dearThenCheap {}",
        a.steps.elaboration
    );
    assert!(
        b.steps.elaboration < 70_000,
        "dearThenCheap2 {}",
        b.steps.elaboration
    );
}

/// An implicit family applied to a LATER EXPLICIT argument of the signature (`{{P : Bool → Type}}
/// … (b : Bool) → P b`, an induction principle's motive) is not a pattern a use can count on — `b`
/// may be `true` there.
#[test]
fn an_implicit_applied_to_an_explicit_argument_is_not_determined() {
    undetermined(
        &format!(
            "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev Bool-ind : {{P : Bool → Type 0}} → P true → P false → (b : Bool) → P b
Bool-ind t f true = t
Bool-ind t f false = f
"
        ),
        "Bool-ind",
        "{P}",
    );
}

/// A result type that unfolds to further Πs (`fr : {{n}} → F n` with `F n = (b : Bool) → D b n`): a
/// use may apply `fr` past its declared arguments, so those binders are arguments a use
/// instantiates, not variables the type binds — a function by cases on `b` hides `n` exactly as it
/// would on a declared `(b : Bool)`.
#[test]
fn binders_of_an_unfolded_result_type_are_use_instantiated() {
    undetermined(
        &format!(
            "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev D : Bool → ℕ → Type 0
D true n = Vec ℕ n → ℕ
D false n = ℕ

abbrev F : ℕ → Type 0
F n = (b : Bool) → D b n

abbrev fr : {{n : ℕ}} → F n
fr = elim [ true ↦ λ v. zero | false ↦ zero ]
"
        ),
        "fr",
        "{n}",
    );
    // a plain Π in the unfolded result still determines through its domain (result-class)
    let (d, h) = with(
        &format!(
            "{PRE}
abbrev G : ℕ → Type 0
G n = Vec ℕ n → ℕ

abbrev g : {{n : ℕ}} → G n
g = λ v. zero

abbrev u : ℕ
u = g (cons zero nil)
"
        ),
        |c| (decl(c, "g"), hows(c, "g")),
    );
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(h, vec![Some(How::ByResult)]);
}

/// An explicit binder APPLIED is an opaque constant to the check, so a λ inside its argument binds
/// a variable the type binds and `(P : (ℕ → ℕ) → Type 0) {n} → P (λ y. h y n zero) → ℕ` passes (the
/// eliminator is stuck on `y`) — the stated price being that a use whose `P` applies the λ
/// (`λ f. Vec ℕ (f 1)`) can leave `n` to its report, like `P := λ _. ℕ` does for `P a`.
#[test]
fn a_lambda_under_an_explicit_head_binds_a_variable_the_type_binds() {
    let (g, u) = with(
        &format!(
            "{PRE}
abbrev h : ℕ → ℕ → ℕ → ℕ
h zero a b = a
h (suc k) a b = h k b a

abbrev g : (P : (ℕ → ℕ) → Type 0) {{n : ℕ}} → P (λ y. h y n zero) → ℕ
g P x = zero

abbrev useG : Vec ℕ zero → ℕ
useG v = g (λ f. Vec ℕ (f (suc zero))) v
"
        ),
        |c| (decl(c, "g"), decl(c, "useG")),
    );
    assert_eq!(g.status, Status::Admitted, "{g:?}");
    assert_eq!(u.status, Status::Unsolved, "{u:?}");
}

/// A variable applied AS A PATH is, wherever a face of its type holds, what that face states — `(L : Path (ℕ → Type 0) K VN) (i : 𝕀) {n} →
/// L i n → ℕ` at `i := 0` asks `K n ≡ ℕ` and loses `n` — so its arguments do not count. Nor do they with the dimension bound inside the
/// argument (`(i : 𝕀) → L i n`): the check does not know the faces of the type of `L`.
#[test]
fn a_variable_applied_as_a_path_hides_its_arguments() {
    let pre = format!(
        "{PRE}
abbrev Path1 : (A : Type 1) → A → A → Type 1
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev K : ℕ → Type 0
K m = ℕ

abbrev VN : ℕ → Type 0
VN n = Vec ℕ n
"
    );
    undetermined(
        &format!(
            "{pre}\nabbrev g : (L : Path1 (ℕ → Type 0) K VN) (i : 𝕀) {{n : ℕ}} → L i n → ℕ\ng L i x = zero\n"
        ),
        "g",
        "{n}",
    );
    undetermined(
        &format!(
            "{pre}\nabbrev f : (L : Path1 (ℕ → Type 0) K VN) {{n : ℕ}} → ((i : 𝕀) → L i n) → ℕ\nf L x = zero\n"
        ),
        "f",
        "{n}",
    );
}

/// A path type's FAMILY is searched before its BOUNDARY, and the search stops once every implicit is
/// found: `same-tree : {A} {a} → Path (TreeOver A) (fullOver a n20) (fullOver a n20)` finds `A` in
/// the family (under Π formers once `TreeOver` unfolds) and then `a` at the first leaf of the first
/// endpoint — a definition applied to the implicits, so unfolded (§4.11: "checked with definitions
/// unfolded"), to a full binary tree of Church depth 20 whose leaves are `l a` under λs and
/// variables the type binds: rigid, so `a`, which occurs ONLY in the boundary, is still reached and
/// is result-determined like `A`: under 10,000 elaboration steps (the passes re-walk the type, and
/// the check reads the arguments of each `both {A} t u` once more, syntactically, before opening
/// it, `A` being settled by then). Searched boundary-first the
/// two endpoints are 2²¹ leaves walked whole before `A` is looked for, at over 10⁷ steps: §4.11's
/// verdict is the same either way, the figure pinned here is the search's cost. Likewise a cubical
/// SUBTYPE's type before its partial element: `capped : {A} (i : 𝕀) (u : Nat) → TreeOver A [ i = 0 ↦
/// grow A n20 ]` (a mixed telescope, so `A [ … ]` is the subtype, not the extension type's sugar)
/// finds `A` in `TreeOver A` and never walks the partial element — a tree of 2²⁰ nodes under a face
/// about the SIGNATURE's dimension, where nothing would count anyway: 133 steps (5.3·10⁶ if it is walked).
#[test]
fn a_path_type_s_family_is_searched_before_its_boundary() {
    let pre = "\
abbrev Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n20 : Nat
n20 = mul n2 n10

abbrev TreeOver : Type 1 → Type 2
TreeOver A = (T : Type 1) → (T → T → T) → (A → T) → T

abbrev leafAt : {A : Type 1} → A → TreeOver A
leafAt a = λ T n l. l a

abbrev both : {A : Type 1} → TreeOver A → TreeOver A → TreeOver A
both t u = λ T n l. n (t T n l) (u T n l)

abbrev fullOver : {A : Type 1} → A → Nat → TreeOver A
fullOver {A} a k = k (TreeOver A) (λ t. both t t) (leafAt a)

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev TreeOver' : Type 1 → Type 2
TreeOver' A = (T : Type 1) → (T → T → T) → (A → T) → T → T

abbrev tip : {A : Type 1} → TreeOver' A
tip = λ T n l e. e

abbrev both' : {A : Type 1} → TreeOver' A → TreeOver' A → TreeOver' A
both' t u = λ T n l e. n (t T n l e) (u T n l e)

abbrev grow : (A : Type 1) → Nat → TreeOver' A
grow A k = k (TreeOver' A) (λ t. both' t t) tip
";
    let (tree, tree_h, capped, capped_h) = with(
        &format!(
            "{pre}
abbrev same-tree : {{A : Type 1}} {{a : A}} → Path {{2}} (TreeOver A) (fullOver a n20) (fullOver a n20)
same-tree = refl

abbrev capped : {{A : Type 1}} (i : 𝕀) (u : Nat) → TreeOver' A [ i = 0 ↦ grow A n20 ]
capped {{A}} i u = grow A n20
"
        ),
        |c| {
            (
                decl(c, "same-tree"),
                hows(c, "same-tree"),
                decl(c, "capped"),
                hows(c, "capped"),
            )
        },
    );
    assert_eq!(tree.status, Status::Admitted, "{tree:?}");
    assert_eq!(tree_h, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert!(
        tree.steps.elaboration < 10_000,
        "stating `same-tree` took {} elaboration steps: was an endpoint's tree walked before the family?",
        tree.steps.elaboration
    );
    assert_eq!(capped.status, Status::Admitted, "{capped:?}");
    assert_eq!(capped_h, vec![Some(How::ByResult), None, None]);
    assert!(
        capped.steps.elaboration < 5_000,
        "stating `capped` took {} elaboration steps: was the partial element walked before the type?",
        capped.steps.elaboration
    );
}

/// The walk opens each value NODE once per mode under one theory, so its cost follows the value graph,
/// not the unfolded tree (here at Church depth 30 — 2³⁰ leaves read as a tree). `BigDom k X = k
/// (Type 0) (λ T. T × T) X` (and `G`, a universe up) is thirty Σ nodes, each shared by both fields
/// of the one above; `BigI` shares its `T` below two DISTINCT dimension binders, which add no
/// equation, so the set is kept across them. `slow`'s path family is a Π whose domain is the graph
/// over `X` (unfolded: its argument names an implicit) and whose codomain names `X`; `shared`'s is a
/// Σ whose last field mentions the graph over `A`, found at its first leaf while `a` is still
/// open; `dagwalk` meets the graph in an ARGUMENT with `Y` only in the far endpoint, so no early
/// exit can help in any visiting order; `twice`'s graph carries `y` softly (under `◌+◌` by cases
/// on the explicit `m`) so nothing is ever determined early and every level unfolds; and `nested`'s
/// argument type is a thousand applications of an alias `F T = T × T` one inside the other, each
/// of which is PROBED for an implicit before it is unfolded — with the probe's answers memoized per
/// node, a thousand probes of one node each instead of the i-th probing all i below it (5·10⁵
/// arrivals). All five are admitted, the first four in 437–672 steps, `nested` in 9,010; with every arrival opened
/// `slow`, `shared` and `dagwalk` each abort at 4.8 GB after ≈11 s under a 10 GB address-space
/// cap with a few hundred steps COUNTED — the walk charged nothing of its own; uncapped, `slow`
/// was measured reaching the task's 8 GiB store limit after 18 s — and `twice`, whose tree IS
/// charged through the instantiations it forces, stops at the 10⁷-step limit.
#[test]
fn a_shared_value_is_opened_once() {
    let pre = "\
abbrev Nat : Type 2
Nat = (N : Type 1) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n3 : Nat
n3 = λ N s z. s (s (s z))

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n30 : Nat
n30 = mul n3 n10

abbrev BigDom : Nat → Type 0 → Type 0
BigDom k X = k (Type 0) (λ T. T × T) X

abbrev BigTy : Nat → Type 0 → Type 0
BigTy k X = BigDom k X → X

abbrev cst : {X : Type 0} → X → BigTy n30 X
cst x = λ _. x

abbrev BigI : Nat → Type 0 → Type 0
BigI k E = k (Type 0) (λ T. ((i : 𝕀) → T [ ]) × ((j : 𝕀) → T [ ])) E

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev Nat' : Type 3
Nat' = (N : Type 2) → (N → N) → N → N

abbrev m2 : Nat'
m2 = λ N s z. s (s z)

abbrev m5 : Nat'
m5 = λ N s z. s (s (s (s (s z))))

abbrev mul' : Nat' → Nat' → Nat'
mul' a b = λ N s z. a N (b N s) z

abbrev m30 : Nat'
m30 = mul' (λ N s z. s (s (s z))) (mul' m2 m5)

abbrev G : Type 1 → Nat' → Type 1
G A k = k (Type 1) (λ t. t × t) A
";
    // a thousand nested applications of the alias `F`, for `nested`
    let nest = format!("{}X{}", "F (".repeat(1000), ")".repeat(1000));
    let out = with(
        &format!(
            "{PRE}{pre}
abbrev slow : {{X : Type 0}} {{x : X}} → Path {{0}} (BigTy n30 X) (cst x) (cst x)
slow = refl

abbrev shared : {{A : Type 1}} {{a : A}} → Path {{2}} ((T : Type 1) × T × (G A m30 → G A m30)) (A , a , λ g. g) (A , a , λ g. g) → A
shared p = (p 0).1

abbrev dagwalk : {{X Y : Type 0}} → Path {{1}} (Type 0) (BigDom n30 X) Y → BigDom n30 X → Y
dagwalk p v = coe 0 1 (i. p i) v

abbrev twice : {{X : Type 0}} (m : ℕ) {{y : ℕ}} → Path {{1}} (Type 0) (BigI n30 (Vec X (m + y))) (Vec X y) → ℕ
twice m p = m

abbrev F : Type 0 → Type 0
F T = T × T
