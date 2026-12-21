// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple pattern at a type that is not yet known says that the type is a product, where nothing else can decide it any more
//! (spec §4.4, §4.5). And a projection of a variable in a metavariable's spine is a variable of its own (spec §5.3, §5.9).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

plus : ℕ → ℕ → ℕ
plus a b = a

both : {G : Type 0} → (G → ℕ) → (G → ℕ) → ℕ
both f g = zero

app : {A : Type 0} → (A → ℕ) → A → ℕ
app f a = f a

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
}

fn status(c: &Checked, name: &str) -> Status {
    c.decls.iter().find(|d| d.name == name).expect(name).status
}

fn refused(c: &Checked, name: &str) -> Vec<EK> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    d.errors.iter().map(|e| e.kind.clone()).collect()
}

/// What `name` still owes, as the report describes it.
fn owed(c: &Checked, name: &str) -> Vec<String> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    (d.obligations.iter().map(|o| o.origin.describe.clone())).collect()
}

/// Nothing but the two patterns says what `{G}` is. Its components' types are then decided by their uses.
#[test]
fn the_pattern_says_that_the_domain_is_a_product() {
    let src = "\
two : ℕ
two = both (λ (x, y). x) (λ (x, y). suc y)

three : ℕ
three = both (λ (x, y, z). plus x z) (λ (x, y, z). y)

nested-first : ℕ
nested-first = both (λ ((x, y), z). plus x z) (λ ((x, y), z). y)

nested-second : ℕ
nested-second = both (λ (z, (x, y)). plus x z) (λ (z, (x, y)). y)

both' {ℓ} : {G : Type ℓ} → (G → ℕ) → (G → ℕ) → ℕ
both' f g = zero

at-a-level-parameter : ℕ
at-a-level-parameter = both' (λ (x, y). x) (λ (x, y). suc y)

a-let-pattern : ℕ
a-let-pattern = both (λ q. let (x, y) = q in x) (λ (x, y). suc y)

outside-any-application : ℕ
outside-any-application = let f : _ → ℕ = λ (x, y). plus x y in f (zero, zero)
";
    with(src, |c| {
        for name in [
            "two",
            "three",
            "nested-first",
            "nested-second",
            "at-a-level-parameter",
            "a-let-pattern",
            "outside-any-application",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?}",
                owed(c, name)
            );
        }
    });
}

/// It waits first. What a later argument or the expected type decides is decided by that, and a clash is told as it was.
#[test]
fn what_else_can_decide_the_domain_decides_it() {
    let src = "\
a-later-argument : ℕ × ℕ → ℕ
a-later-argument p = app (λ (x, y). x) p

a-later-clash : ℕ → ℕ
a-later-clash k = app (λ (x, y). x) k

an-inner-one-waits-for-its-own-call : ℕ × ℕ → ℕ
an-inner-one-waits-for-its-own-call q = both (λ (x, y). app (λ (u, v). u) q) (λ (x, y). plus x y)
";
    with(src, |c| {
        assert_eq!(status(c, "a-later-argument"), Status::Admitted);
        assert_eq!(refused(c, "a-later-clash"), [EK::ExpectedRecord]);
        let inner = "an-inner-one-waits-for-its-own-call";
        assert_eq!(status(c, inner), Status::Admitted, "{:?}", owed(c, inner));
    });
}

/// A component that no use decides is owed, and the report says which it is.
#[test]
fn a_component_that_nothing_decides_is_owed() {
    let src = "\
f : ℕ
f = both (λ (x, y). x) (λ (x, y). suc x)
";
    with(src, |c| {
        assert_eq!(status(c, "f"), Status::Unsolved);
        let owed = owed(c, "f");
        assert!(
            owed.iter().any(|o| o.starts_with("the type of the component `.1` of the implicit argument {G} of `both` (a `×` type of 2 components")),
            "{owed:?}"
        );
    });
}

/// A component's type may hang on an earlier component: `v : ?A₁ p.0` for the pair's unseen variable `p`, and `?A₁ p.0 ≟ Vec ℕ p.0` is
/// solved, since `p.0` has a position in that spine.
#[test]
fn a_components_type_may_hang_on_an_earlier_component() {
    let src = "\
len : (n : ℕ) → Vec ℕ n → ℕ
len n v = n

len₂ : (n m : ℕ) → Vec ℕ (plus n m) → ℕ
len₂ n m v = n

one : {G : Type 0} → (G → ℕ) → ℕ
one f = zero

one' {ℓ} : {G : Type ℓ} → (G → ℕ) → ℕ
one' f = zero

two : ℕ
two = one (λ (n, v). len n v)

at-a-level-parameter : ℕ
at-a-level-parameter = one' (λ (n, v). len n v)

three : ℕ
three = one (λ (n, m, v). len₂ n m v)

nested : ℕ
nested = one (λ ((a, b), c). plus b (len a c))

a-let-pattern : ℕ
a-let-pattern = one (λ q. let (n, v) = q in len n v)

written-as-blanks : ℕ
written-as-blanks = one {G = (n : _) × _} (λ (n, v). len n v)

first : {A : Type 0} → (n : ℕ) → Vec A n → A → A
first n v a = a

beside-an-implicit-made-under-the-pattern : ℕ
beside-an-implicit-made-under-the-pattern = one (λ (n, v). first n v zero)
";
    with(src, |c| {
        for name in [
            "two",
            "at-a-level-parameter",
            "three",
            "nested",
            "a-let-pattern",
            "written-as-blanks",
            "beside-an-implicit-made-under-the-pattern",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
        }
    });
}

/// What the spine does not hold stays out of scope: the variable itself, and another of its projections. Such a pair waits, and nothing is chosen.
#[test]
fn what_the_spine_does_not_hold_is_not_in_scope() {
    let src = "\
data T : ℕ × ℕ → Type 0 where
  mk : (p : ℕ × ℕ) → T p

see : (p : ℕ × ℕ) → T p → ℕ
see p t = zero

pair : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 → ℕ) → ℕ
pair B f = zero

the-variable-itself : ℕ
the-variable-itself = pair _ (λ q b. see q b)

data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

see' : (n : ℕ) → U n → ℕ
see' n u = zero

another-projection : ℕ
another-projection = pair _ (λ q b. see' q.1 b)

-- (and the projection that the spine does hold is)
the-one-that-it-holds : ℕ
the-one-that-it-holds = pair _ (λ q b. see' q.0 b)
";
    with(src, |c| {
        for name in ["T", "see", "pair", "U", "see'"] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?}",
                refused(c, name)
            );
        }
        assert_eq!(status(c, "the-variable-itself"), Status::Unsolved);
        assert_eq!(status(c, "another-projection"), Status::Unsolved);
        assert_eq!(status(c, "the-one-that-it-holds"), Status::Admitted);
    });
}

/// Each projection goes to its own λ. Here two of one type stand in one spine and the right-hand side swaps them, so the solution is `λ a b. R b a`. The last
/// argument is checked at that solution applied to two numbers: one order is admitted and the other refused. (No kernel check would see
/// two stand-ins of one type confused: the outcome would be well typed.)
#[test]
fn each_projection_goes_to_its_own_binder() {
    let src = "\
data R : ℕ → ℕ → Type 0 where
  mk : (a b : ℕ) → R a b

see : (a b : ℕ) → R a b → ℕ
see a b r = zero

one-variable : (B : ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 q.1 → ℕ) → B zero (suc zero) → ℕ
one-variable B f b = zero

of-one-variable : ℕ
of-one-variable = one-variable _ (λ q b. see q.1 q.0 b) (mk (suc zero) zero)

of-one-variable-confused : ℕ
of-one-variable-confused = one-variable _ (λ q b. see q.1 q.0 b) (mk zero (suc zero))

two-variables : (B : ℕ → ℕ → Type 0) → ((p q : ℕ × ℕ) → B p.0 q.0 → ℕ) → B zero (suc zero) → ℕ
two-variables B f b = zero

of-two-variables : ℕ
of-two-variables = two-variables _ (λ p q b. see q.0 p.0 b) (mk (suc zero) zero)

of-two-variables-confused : ℕ
of-two-variables-confused = two-variables _ (λ p q b. see q.0 p.0 b) (mk zero (suc zero))

deeper : (B : ℕ → ℕ → Type 0) → ((q : (ℕ × ℕ) × ℕ) → B q.0.0 q.0.1 → ℕ) → B zero (suc zero) → ℕ
deeper B f b = zero

of-a-deeper-path : ℕ
of-a-deeper-path = deeper _ (λ q b. see q.0.1 q.0.0 b) (mk (suc zero) zero)

of-a-deeper-path-confused : ℕ
of-a-deeper-path-confused = deeper _ (λ q b. see q.0.1 q.0.0 b) (mk zero (suc zero))

compared : (B : ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 q.1) → B zero (suc zero) → ℕ
compared B f b = zero

swapped : (q : ℕ × ℕ) → R q.1 q.0
swapped q = mk q.1 q.0

of-a-binder-of-conversions : ℕ
of-a-binder-of-conversions = compared _ swapped (mk (suc zero) zero)

of-a-binder-of-conversions-confused : ℕ
of-a-binder-of-conversions-confused = compared _ swapped (mk zero (suc zero))
";
    with(src, |c| {
        for name in [
            "of-one-variable",
            "of-two-variables",
            "of-a-deeper-path",
            "of-a-binder-of-conversions",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
            let confused = format!("{name}-confused");
            assert_eq!(status(c, &confused), Status::Rejected, "{confused}");
        }
    });
}

/// A field of a declared record, or of a record type with labels and no name, gets its own binder in the solution, as a component of a product
/// does: two fields that the right-hand side swaps, as in the test above; a record of one field; a field whose type depends on the field before
/// it. Each `-confused` twin is refused because its last argument is checked at that solution, at other indices.
#[test]
fn a_field_with_a_name_goes_to_its_own_binder_too() {
    let src = "\
data R : ℕ → ℕ → Type 0 where
  mk : (a b : ℕ) → R a b

see : (a b : ℕ) → R a b → ℕ
see a b r = zero

record Two : Type 0 where
  fst : ℕ
  snd : ℕ

declared : (B : ℕ → ℕ → Type 0) → ((q : Two) → B q.fst q.snd → ℕ) → B zero (suc zero) → ℕ
declared B f b = zero

of-a-declared-record : ℕ
of-a-declared-record = declared _ (λ q b. see q.snd q.fst b) (mk (suc zero) zero)

of-a-declared-record-confused : ℕ
of-a-declared-record-confused = declared _ (λ q b. see q.snd q.fst b) (mk zero (suc zero))

labels : (B : ℕ → ℕ → Type 0) → ((q : record { x : ℕ; y : ℕ }) → B q.x q.y → ℕ) → B zero (suc zero) → ℕ
labels B f b = zero

of-labels-alone : ℕ
of-labels-alone = labels _ (λ q b. see q.y q.x b) (mk (suc zero) zero)

of-labels-alone-confused : ℕ
of-labels-alone-confused = labels _ (λ q b. see q.y q.x b) (mk zero (suc zero))

record One : Type 0 where
  only : ℕ

data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

seeU : (n : ℕ) → U n → ℕ
seeU n u = zero

one : (B : ℕ → Type 0) → ((q : One) → B q.only → ℕ) → B (suc zero) → ℕ
one B f b = zero

of-one-field : ℕ
of-one-field = one _ (λ q b. seeU q.only b) (mk' (suc zero))

of-one-field-confused : ℕ
of-one-field-confused = one _ (λ q b. seeU q.only b) (mk' zero)

record Sized : Type 0 where
  len : ℕ
  vec : Vec ℕ len

data S : (n : ℕ) → Vec ℕ n → Type 0 where
  mkS : (n : ℕ) → (v : Vec ℕ n) → S n v

seeS : (n : ℕ) → (v : Vec ℕ n) → S n v → ℕ
seeS n v s = zero

dependent : (B : (n : ℕ) → Vec ℕ n → Type 0) → ((q : Sized) → B q.len q.vec → ℕ) → B zero nil → ℕ
dependent B f b = zero

of-a-field-that-depends-on-another : ℕ
of-a-field-that-depends-on-another = dependent _ (λ q b. seeS q.len q.vec b) (mkS zero nil)

of-a-field-that-depends-on-another-confused : ℕ
of-a-field-that-depends-on-another-confused = dependent _ (λ q b. seeS q.len q.vec b) (mkS (suc zero) (cons zero zero nil))
";
    with(src, |c| {
        for name in [
            "of-a-declared-record",
            "of-labels-alone",
            "of-one-field",
            "of-a-field-that-depends-on-another",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
            let confused = format!("{name}-confused");
            assert_eq!(status(c, &confused), Status::Rejected, "{confused}");
            assert_eq!(refused(c, &confused), [EK::TypeMismatch], "{confused}");
        }
    });
}

/// Other places of such a spine: under a binder that conversion itself goes under; beside an entry whose type hangs on the projection, at a written
/// binder and at one of conversion's; at a metavariable whose own codomain does; two metavariables at one projection; beside a dimension.
#[test]
fn other_places_of_a_projection_in_a_spine() {
    let src = "\
