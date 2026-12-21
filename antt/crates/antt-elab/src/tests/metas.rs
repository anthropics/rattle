// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Metavariables (spec §5): omitted implicit arguments, omitted level arguments and `_`
//! become metavariables; the unifier (rule by rule in antt's `tests/unifier_rules.rs`) solves
//! the ones the constraints determine and the declaration is then zonked and admitted; one that
//! ends undetermined is not given to the kernel but reported, with its origin, its closed type
//! and the comparisons that waited on it; a comparison that had to wait and turns out false once
//! a solution arrives keeps the declaration out of the kernel too.

use super::KERNEL_ONLY_PRE;
use super::growth::grows_less_than;
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |stack| {
        // (a text that includes KERNEL_ONLY_PRE tests what only the kernel refuses, so the door lies)
        let _only = (src.contains(super::KERNEL_ONLY_PRE)).then(super::TheDoorLies::here);
        f(&check_file(&src, stack))
    })
}

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

abbrev id {ℓ} : {A : Type ℓ} → A → A
id x = x

abbrev const : {A B : Type 0} → A → B → A
const a b = a
";

/// An omitted implicit argument is a metavariable, and unification determines it: `id (suc zero)`
/// elaborates to `id {0} {ℕ} (suc zero)` — the type argument from the explicit argument's type,
/// the level from that type's universe — and the zonked term is admitted by the kernel.
#[test]
fn an_omitted_implicit_is_inferred_and_admitted() {
    let (status, unsolved, errors) = with(
        &format!("{PRE}\nabbrev two : ℕ\ntwo = id (suc zero)\n"),
        |c| {
            let d = c
                .decls
                .iter()
                .find(|d| d.name == "two")
                .expect("two")
                .clone();
            (d.status, d.obligations, d.errors)
        },
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert!(unsolved.is_empty(), "{unsolved:?}");
    assert_eq!(status, Status::Admitted);
}

/// A function that is found under an eliminator is written with no λ round it, as a blank and as an instance.
#[test]
fn a_function_found_under_an_eliminator_gets_no_lambda() {
    let text = "abbrev pick : {A : Type 0} → (A → List A) → A → ℕ\npick d a = elim (d a) [ nil ↦ zero | cons _ _ ↦ suc zero ]\n\n\
        record P {A : Type 0} (f : A → ℕ) : Type 0 where\n  v : ℕ\n\nrecord R (d : ℕ → List ℕ) : Type 0 where\n  v : ℕ\n\n\
        blank : {d : ℕ → List ℕ} → P (pick d) → R d → ℕ\nblank p r = zero\n\n\
        abbrev t : (e : ℕ → List ℕ) → P (pick e) → R e → ℕ\nt e p r = blank p r\n\n\
        record Is (A : Type 0) (a : A) : Type 0 where\n  v : List ℕ\n\n\
        looked_up : {A : Type 0} ⦃d : (a : A) → Is A a⦄ → P (λ a. pick (λ _. (d a).v) zero) → ℕ\nlooked_up p = zero\n\n\
        abbrev u : (A : Type 0) ⦃e : (a : A) → Is A a⦄ → P (λ a. pick (λ _. (e a).v) zero) → ℕ\nu A p = looked_up p\n";
    for name in ["t", "u"] {
        let argument = with(&format!("{PRE}\n{text}"), move |c| {
            let def = (c.lookup_written(name)).and_then(|d| c.globals.def(d));
            let Some(antt_terms::globals::DefBody::Checked(body)) = def.map(|it| it.body) else {
                panic!("{name}: {:?}", c.decls.last().map(|d| &d.errors))
            };
            let (ts, mut todo, mut lambdas) = (c.globals.terms(), vec![body], 0);
            while let Some(t) = todo.pop() {
                lambdas += usize::from(matches!(ts.get(t), antt_terms::syntax::Tm::Lam(..)));
                ts.each_child(t, &mut |part| todo.push(part));
            }
            lambdas
        });
        assert_eq!(argument, 3, "{name}");
    }
}

/// A field of a blank that nothing decides gets a note that says what to write; a blank that is no field does not.
#[test]
fn an_open_field_of_a_blank_is_told_what_to_write() {
    let src = format!(
        "{PRE}
record Two : Type 0 where
  a : ℕ
  b : ℕ

data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

by_a : (i : Two) → Is i.a → ℕ
by_a i p = zero

field : (j : Two) → Is j.a → ℕ
field j p = by_a _ p

whole : ℕ
whole = const zero (id {{0}} {{A = ℕ}} _)
"
    );
    let noted = with(&src, |c| {
        ["field", "whole"].map(|name| {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            assert_eq!(d.status, Status::Unsolved, "{d:?}");
            (d.obligations.iter())
                .all(|o| o.note.as_ref().is_some_and(|n| n.contains("`search L`")))
        })
    });
    assert_eq!(noted, [true, false]);
}

/// Metavariables created under binders (closed over the context `x y`) are solved through their
/// spines: `const x y` with both type arguments omitted is admitted.
#[test]
fn metavariables_under_binders_are_solved_through_their_spines() {
    let d = with(
        &format!("{PRE}\nabbrev k : ℕ → ℕ → ℕ\nk x y = const x y\n"),
        |c| c.decls.iter().find(|d| d.name == "k").expect("k").clone(),
    );
    assert!(d.errors.is_empty(), "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// `_` where a type is expected of it is a metavariable like an omitted implicit (and is solved
/// like one); where nothing says its type it cannot stand.
#[test]
fn a_placeholder_is_a_metavariable_in_checked_position_only() {
    let (p, q) = with(
        &format!("{PRE}\nabbrev p : ℕ\np = id {{0}} {{A = _}} zero\n\nabbrev q : ℕ\nq = _ zero\n"),
        |c| {
            let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
            (get("p"), get("q"))
        },
    );
    // `{A = _}` is determined by `zero : ℕ` and the declaration is admitted
    assert_eq!(p.status, Status::Admitted, "{p:?}");
    assert_eq!(q.status, Status::Rejected);
    assert_eq!(q.errors[0].kind, EK::CannotInfer);
}

/// Written implicits and levels still elaborate exactly as before (no metavariable is made), and
/// a mismatch not involving a metavariable is still an error, located as before.
#[test]
fn written_arguments_make_no_metavariables_and_rigid_mismatches_still_fail() {
    let (ok, bad) = with(
        &format!(
            "{PRE}\nabbrev ok : ℕ\nok = id {{0}} {{A = ℕ}} zero\n\nabbrev bad : List ℕ\nbad = id {{0}} {{A = ℕ}} zero\n"
        ),
        |c| {
            let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
            (get("ok"), get("bad"))
        },
    );
    assert_eq!(ok.status, Status::Admitted, "{ok:?}");
    assert!(ok.obligations.is_empty());
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
}

/// The signature is settled before the body (spec §5.7): a metavariable left in the signature
/// is reported and the body is not elaborated against it.
/// A constructor checked against a type that is not yet known BENEATH a Π it is η-expanded
/// against (`app suc` with `app : {F : ℕ → Type 0} → ((n : ℕ) → F n) → F zero`: after the
/// binder the goal is `?F n`): a constructor of a plain data type says its type there, as it does
/// against a flexible goal anywhere else, so `F := λ n. ℕ` and the term is admitted; one of a
/// parametrized type refines the goal to its data type and goes on (a shared
/// name cannot and says THAT, not "?F n is not a data type"); a constant constructor
/// peeled past its arity is the arity mismatch it is.
#[test]
fn a_constructor_under_eta_expansion_against_an_unknown_type_says_its_type() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

abbrev app : {{F : ℕ → Type 0}} → ((n : ℕ) → F n) → F zero
app f = f zero

abbrev c7 : ℕ
c7 = app suc

abbrev c11 : ℕ
c11 = app (vcons zero)

-- `on` is both Bit's and Bit2's: the shared name is the reason given
data Bit : Type 0 where
  on : Bit

data Bit2 : Type 0 where
  on : Bit2

abbrev c12 : ℕ
c12 = app on

abbrev bad : Bool
bad = app true

abbrev h4 : ℕ
h4 = app {{F = λ n. ?}} suc

abbrev app' : (F : ℕ → Type 0) → ((n : ℕ) → F (suc n)) → F (suc zero)
app' F f = f zero

abbrev p1 : ℕ
p1 = app' _ suc

-- waits, goes on at ℕ, and is then found false: the later argument makes F := λ n. Bool
abbrev app4 : (F : ℕ → Type 0) → ((n : ℕ) → F (suc n)) → ((n : ℕ) → F n) → ℕ
app4 F f g = zero

abbrev p3 : ℕ
p3 = app4 _ suc (λ n. true)
"
    );
    let (decls, nf7) = with(&src, |c| (c.decls.clone(), c.normal_form("c7").ok()));
    let get = |n: &str| decls.iter().find(|d| d.name == n).expect("decl").clone();
    assert_eq!(get("c7").status, Status::Admitted, "{:?}", get("c7"));
    assert_eq!(nf7.as_deref(), Some("suc zero"));
    // (a constructor of ONE data type refines `?F n` to `Vec ?A ?i` and goes
    // on, §4.5 — so `vcons zero`, under-applied, now fails where its missing field `Vec A n`
    // meets the binder's `ℕ`, a located mismatch instead of "cannot say its type")
    let c11 = get("c11");
    assert_eq!(c11.errors[0].kind, EK::TypeMismatch, "{c11:?}");
    assert!(
        c11.errors[0]
            .message
            .finding()
            .contains("its next missing field takes a `Vec ℕ"),
        "{c11:?}"
    );
    let c12 = get("c12");
    assert!(
        c12.errors[0]
            .message
            .finding()
            .contains("several data types declare it"),
        "{c12:?}"
    );
    let bad = get("bad");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert!(
        bad.errors[0].message.finding().contains("0 field(s)"),
        "{bad:?}"
    );
    // when the comparison can only WAIT — the goal is a hole's, or no pattern — the constructor
    // still goes on at its own type, as a λ-written twin would: a goal, an obligation, no error
    let h4 = get("h4");
    assert_eq!(h4.status, Status::HasHoles, "{h4:?}");
    assert!(h4.errors.is_empty(), "{h4:?}");
    let p1 = get("p1");
    assert_eq!(p1.status, Status::Unsolved, "{p1:?}");
    assert!(p1.errors.is_empty(), "{p1:?}");
    // … and when what it waited for turns out false, the declaration is rejected at `suc` with
    // the waiting comparison's located error — the optimistic continuation leaks nothing
    let p3 = get("p3");
    assert_eq!(p3.status, Status::Rejected, "{p3:?}");
    assert_eq!(p3.errors[0].kind, EK::TypeMismatch, "{p3:?}");
    assert!(
        p3.errors[0]
            .message
            .finding()
            .contains("had to wait for a metavariable"),
        "{p3:?}"
    );
    let at = &src[p3.errors[0].span.start as usize..p3.errors[0].span.end as usize];
    assert_eq!(at, "suc", "{p3:?}");
}

#[test]
fn the_signature_is_settled_before_the_body() {
    let d = with(
        &format!("{PRE}\nabbrev s : List _\ns = nil {{A = ℕ}}\n"),
        |c| c.decls.iter().find(|d| d.name == "s").expect("s").clone(),
    );
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(d.obligations.len(), 1);
    assert_eq!(d.obligations[0].origin.describe, "`_`");
}

/// An omitted implicit constructor FIELD is a metavariable too (spec §4.5): `{n}` of `tag` is
/// determined by the later field `IsZero n` (§4.11), and left unsolved when that field is `_`.
#[test]
fn an_omitted_implicit_field_is_reported() {
    let d = with(
        &format!(
            "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

data Tagged : Type 0 where
  tag : {{n : ℕ}} → IsZero n → Tagged

abbrev t : Tagged
t = tag _
"
        ),
        |c| c.decls.iter().find(|d| d.name == "t").expect("t").clone(),
    );
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    let field = d
        .obligations
        .iter()
        .find(|u| {
            u.origin
                .describe
                .contains("implicit field {n} of constructor `tag`")
        })
        .unwrap_or_else(|| panic!("{d:?}"));
    assert_eq!(field.ty.glued, "ℕ");
}

/// A metavariable created INSIDE a face is a partial element (its closed type binds the branch's
/// hypothesis as a proof binder, spec §5.8), so it is solved under that face, where its
/// constraint is met: `[ i = 0 ↦ id {0} true | i = 1 ↦ false ]` with `id`'s type argument omitted
/// is admitted, as is the same application under a plain interval binder.
#[test]
fn a_metavariable_under_a_face_is_solved_under_it() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev ends : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
ends i = [ i = 0 ↦ id {{0}} true | i = 1 ↦ false ]

abbrev line : (i : 𝕀) → Bool
line i = id {{0}} true
"
    );
    let (ends, line) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("ends"), get("line"))
    });
    assert!(
        ends.errors.is_empty() && ends.obligations.is_empty(),
        "{ends:?}"
    );
    assert_eq!(ends.status, Status::Admitted, "{ends:?}");
    assert_eq!(line.status, Status::Admitted, "{line:?}");
}

/// A `let`-bound entry is not abstracted over (elaboration-zoo's rule), so a metavariable under a
/// `let` has a pattern spine and is solved: `let y : ℕ = suc x in const x y` is admitted.
#[test]
fn a_metavariable_under_a_let_is_solved() {
    let d = with(
        &format!(
            "{PRE}
abbrev l : ℕ → ℕ
l x = let y : ℕ = suc x in const x y
"
        ),
        |c| c.decls.iter().find(|d| d.name == "l").expect("l").clone(),
    );
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A definition by constructor-pattern clauses goes through the clause compiler; an omitted
/// implicit in a clause body is solved before the compiler's kernel pre-check and confirmation
/// see the (zonked) clauses, and the definition is admitted.
#[test]
fn a_clause_body_with_a_metavariable_is_solved_and_admitted() {
    let d = with(
        &format!(
            "{PRE}
abbrev f : ℕ → ℕ
f zero = id zero
f (suc n) = n
"
        ),
        |c| c.decls.iter().find(|d| d.name == "f").expect("f").clone(),
    );
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A metavariable whose expected type mentions a partial element WRITTEN UNDER THE FACE (a
/// system live only there): closing its type must not evaluate that system outside the face
/// (which would be "a split none of whose clauses holds") — every read-back in `fresh` runs under
/// the hypotheses already placed, never under a weaker theory than the value's own.
/// (Guards against a read-back with nothing assumed.)
#[test]
fn closing_a_type_that_mentions_a_face_local_system_does_not_leave_the_face() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev probe : (i : 𝕀) (P : ([ i = 0 ∨ i = 1 ] → Bool) → Type 0) (p : (g : [ i = 0 ∨ i = 1 ] → Bool) → P g → Bool) → [ i = 0 ] → Bool
probe i P p = [ i = 0 ↦ p ([ i = 0 ↦ true ]) _ ]
"
    );
    let d = with(&src, |c| {
        c.decls
            .iter()
            .find(|d| d.name == "probe")
            .expect("probe")
            .clone()
    });
    assert!(d.errors.is_empty(), "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(d.obligations.len(), 1, "{d:?}");
    // the `_` : P (λ*. …) — closed over i, [ i = 0 ], P, p, with the system read back under i = 0
    assert!(
        d.obligations[0]
            .ty
            .glued
            .starts_with("(i : 𝕀) → [ i = 0 ] →"),
        "{d:?}"
    );
}

/// Where a term must be determined as it is read (an `elim`'s scrutinee type and motive
/// universe; a type under a disjunctive cofibration) and is not, the
/// answer is a located `CannotInfer` naming the metavariable — never the kernel's refusal of a
/// metavariable.
#[test]
fn asking_the_kernel_about_an_undetermined_term_is_a_user_error() {
    let src = format!(
        "{PRE}
abbrev tail : {{A : Type 0}} → List A → List A
tail xs = xs

abbrev len : List ℕ → ℕ
len xs = elim (tail xs) [ nil ↦ zero | cons _ _ ↦ zero ]

abbrev k : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List _ → ℕ
k i xs = zero

abbrev U {{ℓ}} : Type (ℓ + 1)
U = Type ℓ

abbrev kLevel : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → U → ℕ
kLevel i x = zero

abbrev kHole : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List ? → ℕ
kHole i xs = zero
"
    );
    let (len, k) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("len"), get("k"))
    });
    // `tail xs`: the type argument is solved from `xs : List ℕ` before `elim` asks the kernel for
    // the scrutinee's type, so `len` is admitted; `List _` in a SIGNATURE is determined by
    // nothing, and asking the kernel about it is the located user error
    assert!(len.errors.is_empty(), "{len:?}");
    assert_eq!(len.status, Status::Admitted, "{len:?}");
    assert_eq!(k.status, Status::Rejected, "{k:?}");
    assert_eq!(k.errors[0].kind, EK::CannotInfer, "{k:?}");
    assert!(
        k.errors[0].message.finding().contains("not yet determined"),
        "{k:?}"
    );
    // (it names the edit that decides the metavariable, and where it stands is the error's place)
    assert!(
        super::without_the_place(k.errors[0].words())
            .ends_with("(`_`); replace that `_` with the term it stands for"),
        "{k:?}"
    );
    match k.errors[0].related.as_slice() {
        [crate::elab::error::Related::Introduced { describe, at, .. }] => {
            assert_eq!(describe, "`_`");
            assert_eq!(&src[at.start as usize..at.end as usize], "_");
        }
        other => panic!("{other:?}"),
    }
    // (a level metavariable: the edit is the head's level-argument list; a hole: to fill it)
    let (k_level, k_hole) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("kLevel"), get("kHole"))
    });
    assert!(
        (k_level.errors[0].words()).ends_with(
            "is not yet determined — it mentions ?ℓ0 (the level argument {ℓ} of `U`); give `U` its level arguments, `U { … }` (all of them, in the order of its level parameters)"
        ),
        "{k_level:?}"
    );
    assert!(
        matches!(
            k_level.errors[0].related.as_slice(),
            [crate::elab::error::Related::Introduced { name, at, .. }]
                if name == "?ℓ0" && src[at.start as usize..at.end as usize].starts_with('U')
        ),
        "{k_level:?}"
    );
    assert!(
        (k_hole.errors[0].words()).ends_with(
            "is not yet determined here — it mentions ?0 (a hole); fill that hole first"
        ),
        "{k_hole:?}"
    );
    assert!(
        matches!(
            k_hole.errors[0].related.as_slice(),
            [crate::elab::error::Related::Introduced { at, .. }]
                if &src[at.start as usize..at.end as usize] == "?"
        ),
        "{k_hole:?}"
    );
}

/// The same of an `unfold … in`.
#[test]
fn an_undetermined_term_is_a_user_error() {
    let src = format!(
        "{PRE}
abbrev tail : {{A : Type 0}} → List A → List A
tail xs = xs

abbrev len : List ℕ → ℕ
len xs = elim (tail xs) [ nil ↦ zero | cons _ _ ↦ zero ]

abbrev U {{ℓ}} : Type (ℓ + 1)
U = Type ℓ

k : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List _ → ℕ
k i xs = zero

kLevel : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → U → ℕ
kLevel i x = zero

kHole : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List ? → ℕ
kHole i xs = zero

shut : ℕ
shut = zero

abbrev blank : ℕ
blank = let xs : List _ = nil in (unfold shut in const shut xs)

abbrev level : ℕ
level = let T = U in (unfold shut in let h : T → ℕ = λ x. shut in zero)
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let get = |n: &str| decls.iter().find(|d| d.name == n).expect("decl");
    for (n, blank, edit) in [
        (
            "blank",
            "?0 (`_`)",
            "replace the `_` at 37:23 with the term it stands for",
        ),
        (
            "level",
            "?ℓ0 (the level argument {ℓ} of `U`)",
            "give `U` its level arguments, `U { … }` (all of them, in the order of its level parameters)",
        ),
    ] {
        let e = &get(n).errors[0];
        assert_eq!(e.kind, EK::CannotInfer, "{e:?}");
        assert!(
            e.words().contains(blank) && e.words().contains(edit),
            "{e:?}"
        );
    }
}

/// The same refusal for three more origins: a level in the type a constructor states
/// for itself (a constructor takes no level arguments, so: put it where its type is known), a part
/// of a refined metavariable (named by the part's own description, with the edit of the
/// metavariable it is a part of) and such a part's level. Each carries one place. (What draws the refusal is the end of a clause, for a level,
/// or an `unfold … in`, whose words hold the place.)
#[test]
fn the_refusal_for_an_undetermined_term_names_the_edit_for_each_origin() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
data LU {ℓ} : Type ℓ where
  lu : LU
abbrev size {ℓ} : LU {ℓ} → ℕ
size x = zero
abbrev len : {A : Type 0} → List A → ℕ
len xs = zero
abbrev id {ℓ} : {A : Type ℓ} → A → A
id x = x
abbrev id0 : {A : Type 0} → A → A
id0 x = x
shut : ℕ → ℕ
shut n = n
abbrev stated : ℕ → ℕ
stated zero = let x = lu in size x
stated (suc k) = zero
abbrev refined : ℕ
refined = let xs = id0 nil in (unfold shut in shut (len xs))
data LW {ℓ} : Type 0 where
  lw : LW
abbrev wide {ℓ} : LW {ℓ} → ℕ
wide x = zero
abbrev refinedLevel : ℕ → ℕ
refinedLevel zero = let x = id lw in wide x
refinedLevel (suc k) = zero
";
    let rows = [
        (
            "stated",
            " is not yet determined — it mentions ?ℓ0 (the universe level `ℓ` of `LU` in the type that constructor `lu` states for itself); put `lu …` where its data type is known (a signature, an argument of known type, a typed `let`)",
        ),
        (
            "refined",
            "?1 (the argument `A` of `List` in the implicit argument {A} of `id0` (a `List`, since constructor `nil` is checked against it)) is not determined; give the implicit argument {A} of `id0` in full, as `id0 {A = …}`, or bind the expression with a typed `let`",
        ),
        (
            "refinedLevel",
            " is not yet determined — it mentions ?ℓ1 (the universe level of the `LW` that the implicit argument {A} of `id` was refined to, at its level parameter `ℓ`), a part of ?0 (the implicit argument {A} of `id`); give that argument as `id {A = …}`",
        ),
    ];
    let decls = with(src, |c| c.decls.clone());
    for (n, ending) in rows {
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::CannotInfer, "{d:?}");
        assert!(
            d.errors[0].words().ends_with(ending),
            "{n}: {}",
            d.errors[0].words()
        );
        assert!(
            n == "refined"
                || matches!(
                    d.errors[0].related.as_slice(),
                    [crate::elab::error::Related::Introduced { name, describe, .. }]
                        if d.errors[0].message.finding().contains(&format!("{name} ({describe})"))
                ),
            "{n}: {:?}",
            d.errors[0].related
        );
    }
}

/// The edit for an omitted implicit FIELD of a constructor says where its braces go, as the one
/// for an argument does (the next test): straight after the constructor's name when no explicit
/// field comes before it; after the explicit fields that do; and with the constructor written
/// first when it is an operator applied in operator form, in either position. The advised edits
/// of `tagF`, `tagL`, `◌▹◌` and `◌⊲◌`, written out, are admitted; braces straight after the name
/// are refused where the words say so. The three ways a refusal leads into the edit ("give it",
/// "give that field", "give the implicit field … in full,") share one tail. (The last two are drawn by an `unfold … in`,
/// which needs all that it mentions.)
#[test]
fn the_edit_for_an_omitted_implicit_field_says_where_its_braces_go() {
    let src = format!(
        "{PRE}
data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

abbrev Fam : ℕ → Type 0
Fam zero = ℕ × ℕ
Fam (suc n) = ℕ

data Tagged : Type 0 where
  tagF : {{n : ℕ}} → IsZero n → Fam n → Tagged
  tagL : (k : ℕ) {{n : ℕ}} → IsZero n → Fam n → Tagged
  infixr 5 ◌▹◌
  ◌▹◌ : {{n : ℕ}} → IsZero n → Fam n → Tagged
  infixr 5 ◌⊲◌
  ◌⊲◌ : ℕ → {{n : ℕ}} → IsZero n × Fam n → Tagged

abbrev atFirst : Tagged
atFirst = tagF _ (zero , zero)
abbrev atLate : Tagged
atLate = tagL zero _ (zero , zero)
abbrev okFirst : Tagged
okFirst = tagF {{n = zero}} isZero (zero , zero)
abbrev okLate : Tagged
okLate = tagL zero {{n = zero}} isZero (zero , zero)
abbrev badLate : Tagged
badLate = tagL {{n = zero}} zero isZero (zero , zero)
data TagQ : Type 0 → Type 1 where
  tagQ : (k : ℕ) {{n : ℕ}} → IsZero n → TagQ (Fam n)
abbrev useQ : {{X : Type 0}} → TagQ X → ℕ
useQ t = zero
shut : ℕ → ℕ
shut n = n
abbrev atMentioned : ℕ
atMentioned = let t = tagQ zero _ in (unfold shut in shut (useQ t))
abbrev okMentioned : ℕ
okMentioned = let t = tagQ zero {{n = zero}} isZero in elim zero [ zero ↦ useQ t | suc k ↦ zero ]
data PackI : Type 0 → Type 1 where
  packI : (k : ℕ) {{X : Type 0}} → X → PackI X
abbrev useP : {{X : Type 0}} → PackI X → ℕ
useP p = zero
abbrev atPart : ℕ
atPart = let p = packI zero nil in (unfold shut in shut (useP p))
abbrev okPart : ℕ
okPart = let p = packI zero {{X = List ℕ}} nil in elim zero [ zero ↦ useP p | suc k ↦ zero ]
data PackL : Type 1 where
  packL : (k : ℕ) {{X : Type 0}} → X → X → PackL
abbrev owedPart : PackL
owedPart = packL zero nil (elim zero [ zero ↦ nil | suc k ↦ nil ])
abbrev atOp : Tagged
atOp = _ ▹ (zero , zero)
abbrev okOp : Tagged
okOp = ◌▹◌ {{n = zero}} isZero (zero , zero)
abbrev atLateOp : Tagged
atLateOp = zero ⊲ (_ , (zero , zero))
abbrev okLateOp : Tagged
okLateOp = ◌⊲◌ zero {{n = zero}} (isZero , (zero , zero))
abbrev openLate : Tagged
openLate = tagL zero _ _
abbrev openFirst : Tagged
openFirst = tagF _ _
"
    );
    let decls = with(&src, |c| c.decls.clone());
    let decl = |n: &str| {
        (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| {
            panic!(
                "{n}: {:?}",
                decls.iter().map(|d| d.name.as_str()).collect::<Vec<_>>()
            )
        })
    };
    for (n, said) in [
        ("atFirst", "give it as `tagF {n = …}`, or put the tuple"),
        (
            "atOp",
            "give it as `◌▹◌ {n = …}`, with the operator written before its operands (braces cannot stand between an operator's parts), or put the tuple",
        ),
        (
            "atLateOp",
            "give it by writing the operator before its operands, `◌⊲◌ …`, and adding `{n = …}` after the operands that come before it in `◌⊲◌`'s type, or put the tuple",
        ),
        (
            "atMentioned",
            "give that field by adding `{n = …}` after the arguments that come before it in `tagQ`'s type (not straight after `tagQ`)",
        ),
        (
            "atPart",
            "give the implicit field {X} of constructor `packI` in full, by adding `{X = …}` after the arguments that come before it in `packI`'s type (not straight after `packI`)",
        ),
        (
            "atLate",
            "give it by adding `{n = …}` after the arguments that come before it in `tagL`'s type (not straight after `tagL`), or put the tuple",
        ),
    ] {
        let d = decl(n);
        assert_eq!(d.status, Status::Rejected, "{n}: {d:?}");
        assert!(
            d.errors[0].words().contains(said),
            "{n}: {}",
            d.errors[0].words()
        );
    }
    for n in [
        "okFirst",
        "okLate",
        "okOp",
        "okLateOp",
        "okMentioned",
        "okPart",
    ] {
        let d = decl(n);
        assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
    }
    let bad = decl("badLate");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert!(
        (bad.errors[0].message.finding()).contains("`{n = …}` names no implicit field here"),
        "{}",
        bad.errors[0].message.finding()
    );
    // (the report's edit for one left unsolved is the same as a template)
    let open = decl("openLate");
    assert_eq!(open.status, Status::Unsolved, "{:?}", open.errors);
    let o = (open.obligations.iter())
        .find(|o| o.origin.describe.contains("{n} of constructor `tagL`"))
        .unwrap_or_else(|| panic!("{:?}", open.obligations));
    assert_eq!(o.decided_by[0].edit, "tagL … {n = ▢}");
    // (so it is where a case of an `elim` with no motive leaves a part of the field open: the declaration's obligation, docs/elaborator/matches/ §9.7)
    let owed = decl("owedPart");
    assert_eq!(owed.status, Status::Unsolved, "{:?}", owed.errors);
    let o = (owed.obligations.iter())
        .find(|o| o.origin.describe.contains("{X} of constructor `packL`"))
        .unwrap_or_else(|| panic!("{:?}", owed.obligations));
    assert_eq!(o.decided_by[0].edit, "packL … {X = ▢}");
    let first = decl("openFirst");
    let o = (first.obligations.iter())
        .find(|o| o.origin.describe.contains("{n} of constructor `tagF`"))
        .unwrap_or_else(|| panic!("{:?}", first.obligations));
    assert_eq!(o.decided_by[0].edit, "tagF {n = ▢}");
}

/// The edit a refusal offers for an omitted implicit argument says where its braces go: straight
/// after the head when no explicit argument comes before it, after those that do, after `.f` for
/// a record's field (never after the projection function's name), and with the operator written
/// first when the application is in operator form. Each edit, written out, is admitted. (What draws the refusal is a
/// clause's body, which is closed at its end.)
#[test]
fn the_edit_for_an_omitted_implicit_follows_how_its_head_is_applied() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
record Fun : Type 1 where
  map : {X : Type 0} → X → X
  pick : (n : ℕ) {Y : Type 0} → List Y
abbrev first : {B : Type 0} → List B
first = nil
abbrev late : (n : ℕ) {B : Type 0} → List B
late n = nil
infixr 5 ◌⊕◌
abbrev ◌⊕◌ : {A : Type 0} → List A → List A → List A
xs ⊕ ys = ys
abbrev atOp : ℕ → ℕ
atOp zero = elim (nil ⊕ nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atOp (suc k) = zero
abbrev owedOp : ℕ
owedOp = elim (nil ⊕ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev atOpPrefix : ℕ → ℕ
atOpPrefix zero = elim (◌⊕◌ nil nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atOpPrefix (suc k) = zero
abbrev owedOpPrefix : ℕ
owedOpPrefix = elim (◌⊕◌ nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev okOp : ℕ
okOp = elim (◌⊕◌ {A = ℕ} nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev ap_plain : {B : Type 0} → List B → List B
ap_plain xs = xs
abbrev atPlain : ℕ → ℕ
atPlain zero = elim (ap_plain nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atPlain (suc k) = zero
abbrev owedPlain : ℕ
owedPlain = elim (ap_plain nil) [ nil ↦ zero | cons _ _ ↦ zero ]
record Mag : Type 1 where
  infixr 5 ◌∙◌
  ◌∙◌ : {X : Type 0} → List X → List X → List X
  unit : {X : Type 0} → List X
abbrev atFirst : ℕ → ℕ
atFirst zero = elim first as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atFirst (suc k) = zero
abbrev owedFirst : ℕ
owedFirst = elim first [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev atLate : ℕ → ℕ
atLate zero = elim (late zero) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atLate (suc k) = zero
abbrev owedLate : ℕ
owedLate = elim (late zero) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev atField : Fun → ℕ → ℕ
atField F zero = elim (F.map nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atField F (suc k) = zero
abbrev owedField : Fun → ℕ
owedField F = elim (F.map nil) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev badLate : ℕ
badLate = elim (late {B = ℕ} zero) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev badField : Fun → ℕ
badField F = elim (Fun.map {X = List ℕ} F nil) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev atLateField : Fun → ℕ → ℕ
atLateField F zero = elim (F.pick zero) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atLateField F (suc k) = zero
abbrev owedLateField : Fun → ℕ
owedLateField F = elim (F.pick zero) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev okLateField : Fun → ℕ
okLateField F = elim (F.pick zero {Y = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev openLate : ℕ
openLate = let xs = late zero in zero
abbrev openLateField : Fun → ℕ
openLateField F = let xs = F.pick zero in zero
abbrev openField : Fun → ℕ
openField F = let f = F.map in zero
abbrev okFirst : ℕ
okFirst = elim (first {B = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev okLate : ℕ
okLate = elim (late zero {B = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
abbrev okField : Fun → ℕ
okField F = elim (F.map {X = List ℕ} nil) [ nil ↦ zero | cons _ _ ↦ zero ]
mod _ (M : Mag) where
  open M use ◌∙◌, unit
  abbrev atOpened : ℕ → ℕ
  atOpened zero = elim unit as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  atOpened (suc k) = zero
  abbrev owedOpened : ℕ
  owedOpened = elim unit [ nil ↦ zero | cons _ _ ↦ zero ]
  abbrev atOpenedOp : ℕ → ℕ
  atOpenedOp zero = elim (nil ∙ nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  atOpenedOp (suc k) = zero
  abbrev owedOpenedOp : ℕ
  owedOpenedOp = elim (nil ∙ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  abbrev okOpened : ℕ
  okOpened = elim (unit {X = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
  abbrev okOpenedOp : ℕ
  okOpenedOp = elim (◌∙◌ {X = ℕ} nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
mod _ (M : Mag) where
  open M use ◌∙◌ as ◌⋆◌, unit as one
  abbrev owedRenamed : ℕ
  owedRenamed = elim one [ nil ↦ zero | cons _ _ ↦ zero ]
  abbrev owedRenamedOp : ℕ
  owedRenamedOp = elim (nil ⋆ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  abbrev owedSection : ℕ
  owedSection = let f = (◌⋆ nil) in zero
  abbrev okRenamed : ℕ
  okRenamed = elim (◌⋆◌ {X = ℕ} (one {X = ℕ}) nil) [ nil ↦ zero | cons _ _ ↦ zero ]
mod _ (M : Mag) where
  open M use ◌∙◌ as mul
  abbrev atRenamedPrefix : ℕ → ℕ
  atRenamedPrefix zero = elim (mul nil nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  atRenamedPrefix (suc k) = zero
";
    let rows = [
        ("atFirst", "give that argument as `first {B = …}`"),
        (
            "atOp",
            "give that argument as `◌⊕◌ {A = …}`, with the operator written before its operands (braces cannot stand between an operator's parts)",
        ),
        ("atOpPrefix", "give that argument as `◌⊕◌ {A = …}`"),
        ("atPlain", "give that argument as `ap_plain {B = …}`"),
        ("atOpened", "give that argument as `unit {X = …}`"),
        (
            "atOpenedOp",
            "give that argument as `◌∙◌ {X = …}`, with the operator written before its operands (braces cannot stand between an operator's parts)",
        ),
        ("atRenamedPrefix", "give that argument as `mul {X = …}`"),
        (
            "atLateField",
            "give that argument by adding `{Y = …}` after the arguments that come before it in `.pick`'s type, keeping what is written before `.pick` (not as `Fun.pick {Y = …}`)",
        ),
        (
            "atLate",
            "give that argument by adding `{B = …}` after the arguments that come before it in `late`'s type (not straight after `late`)",
        ),
        (
            "atField",
            "give the implicit argument {X} of `Fun.map` in full, by adding `{X = …}` straight after `.map`, keeping what is written before `.map` (not as `Fun.map {X = …}`)",
        ),
    ];
    let decls = with(src, |c| c.decls.clone());
    for (n, ending) in rows {
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        assert_eq!(d.errors[0].kind, EK::CannotInfer, "{d:?}");
        assert!(
            d.errors[0].words().ends_with(ending),
            "{n}: {}",
            d.errors[0].words()
        );
    }
    // (`head {x = …}` straight after the head's name is refused at these two, for that reason)
    for (n, x) in [("badLate", "B"), ("badField", "X")] {
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        assert_eq!(d.status, Status::Rejected, "{n}");
        assert!(
            (d.errors[0].message.finding())
                .contains(&format!("no implicit argument `{x}` is expected here")),
            "{n}: {}",
            d.errors[0].message.finding()
        );
    }
    // (the report's edit for one left unsolved is the same as a template; so it is where an `elim` with no motive matches on such a term: the match goes through, since the head of the type is
    // known, and what is left open is the declaration's obligation: docs/elaborator/matches/ §9.7.)
    for (n, whose, edit) in [
        ("owedFirst", "{B} of `first`", "first {B = ▢}"),
        ("owedOp", "{A} of `◌⊕◌`", "◌⊕◌ {A = ▢}"),
        ("owedOpPrefix", "{A} of `◌⊕◌`", "◌⊕◌ {A = ▢}"),
        ("owedPlain", "{B} of `ap_plain`", "ap_plain {B = ▢}"),
        ("owedLate", "{B} of `late`", "late … {B = ▢}"),
        ("owedLateField", "{Y} of `Fun.pick`", "….pick … {Y = ▢}"),
        ("owedField", "{X} of `Fun.map`", "….map {X = ▢}"),
        ("openLate", "{B} of `late`", "late … {B = ▢}"),
        ("openLateField", "{Y} of `Fun.pick`", "….pick … {Y = ▢}"),
        ("openField", "{X} of `Fun.map`", "….map {X = ▢}"),
        // (an opened field goes by the name that it has at the place)
        ("owedOpened", "{X} of `unit`", "unit {X = ▢}"),
        ("owedOpenedOp", "{X} of `◌∙◌`", "◌∙◌ {X = ▢}"),
        ("owedRenamed", "{X} of `one`", "one {X = ▢}"),
        ("owedRenamedOp", "{X} of `◌⋆◌`", "◌⋆◌ {X = ▢}"),
        ("owedSection", "{X} of `◌⋆◌`", "◌⋆◌ {X = ▢}"),
    ] {
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        assert_eq!(d.status, Status::Unsolved, "{n}: {:?}", d.errors);
        let o = (d.obligations.iter())
            .find(|o| o.origin.describe.contains(whose))
            .unwrap_or_else(|| panic!("{n}: {:?}", d.obligations));
        assert_eq!(o.decided_by[0].edit, edit, "{n}");
    }
    for n in [
        "okFirst",
        "okLate",
        "okField",
        "okOp",
        "okLateField",
        "okOpened",
        "okOpenedOp",
        "okRenamed",
    ] {
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
    }
}

/// A binder whose TYPE binds an interval or cofibration variable (`(k : 𝕀) → A k`,
/// `(φ : 𝔽) → [φ] → …`) before a later interval/cofibration binder of the context: read-back in
/// `fresh` numbers the type's own bound variable after ALL of the context's, so it must run in
/// the full read-back context, not a prefix of it. (Guards against a panic in
/// read-back.)
#[test]
fn closing_over_a_binder_whose_type_binds_a_dimension() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev overline : (A : 𝕀 → Type 0) (a : (k : 𝕀) → A k) (i : 𝕀) → A i
overline A a i = id {{0}} (a i)

abbrev holed : (A : 𝕀 → Type 0) (a : (k : 𝕀) → A k) (i : 𝕀) → A i
holed A a i = ?

abbrev pth : (p : (k : 𝕀) → [ k = 0 ] → Bool) (i : 𝕀) → Bool
pth p i = id {{0}} true

abbrev pc : (p : (φ : 𝔽) → [ φ ] → Bool) (ψ : 𝔽) → Bool
pc p ψ = id {{0}} true
"
    );
    let ds = with(&src, |c| {
        ["overline", "holed", "pth", "pc"]
            .iter()
            .map(|n| c.decls.iter().find(|d| d.name == *n).expect("decl").clone())
            .collect::<Vec<_>>()
    });
    // each closes over binders whose types bind a dimension / a proof / a cofibration variable,
    // and each implicit is then solved through that telescope (the hole stays a goal)
    assert_eq!(ds[0].status, Status::Admitted, "{:?}", ds[0]);
    assert_eq!(ds[1].status, Status::HasHoles, "{:?}", ds[1]);
    assert_eq!(ds[2].status, Status::Admitted, "{:?}", ds[2]);
    assert_eq!(ds[3].status, Status::Admitted, "{:?}", ds[3]);
}

/// `_` never stands for a dimension, a cofibration or a proof (spec §5.2): at a dimension
/// argument it is refused cleanly, saying so (an implicit `{i : 𝕀}`, the other way `_` could meet
/// `𝕀`, is rejected at its declaration — §4.11); and a type whose sort is wholly undetermined is a
/// located "not yet determined", not "expected a type".
#[test]
fn a_placeholder_at_a_cubical_sort_is_refused_cleanly_and_a_universe_valued_implicit_is_solved() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev use0 : (𝕀 → Bool) → Bool
use0 l = l _

abbrev idT : {{A : Type 1}} → A → A
idT x = x

data U : Type 0 where
  mk : idT ℕ → U
"
    );
    let (use0, u) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("use0"), get("U"))
    });
    assert_eq!(use0.status, Status::Rejected, "{use0:?}");
    assert_eq!(use0.errors[0].kind, EK::CannotInfer, "{use0:?}");
    assert!(
        use0.errors[0].message.finding().contains("dimension"),
        "{use0:?}"
    );
    // `idT ℕ`: the type argument is the universe `ℕ` inhabits, found from its sort — admitted
    assert!(u.errors.is_empty(), "{u:?}");
    assert_eq!(u.status, Status::Admitted, "{u:?}");
}

/// A blank that is solved by a function and applied further is written with no redex, which the kernel would not infer.
#[test]
fn an_over_applied_solution_is_written_with_no_redex() {
    let src = "abbrev d : (X : Type 1) (F : Type 1 → Type 1) (z : Type 1) → Type 1\n\
        d X F z = let m : Type 1 → Type 1 = _ in let k : m z → m z = λ a. a in \
        let e : (y : Type 1) → Id (Type 1) (m y) (F y) = λ y. refl in m z\n";
    let nf = with(src, |c| c.normal_form("d"));
    assert_eq!(nf.expect("admitted").trim(), "λ X F z. F z");
}

/// The outcome does not depend on the order in which metavariables happen to be solved: in
/// `app2 (λ x. id x) zero` the type argument of `id` is solved to app2's `?A` while that is still
/// unknown, so the universe of the solution cannot be read off at that moment — the unifier keeps
/// it as an obligation, and once `?A := ℕ` arrives from `zero`, `id`'s level is determined too and
/// the declaration is admitted (as it is when the arguments happen to be met the other way).
#[test]
fn a_type_argument_solved_before_its_own_metavariables_still_determines_the_level() {
    let d = with(
        &format!(
            "{PRE}
abbrev app2 : {{A B : Type 0}} → (A → B) → A → B
app2 f a = f a

abbrev h : ℕ
h = app2 (λ x. id x) zero
"
        ),
        |c| c.decls.iter().find(|d| d.name == "h").expect("h").clone(),
    );
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
}

/// A comparison that had to wait (here `?F zero ≟ ℕ`: `zero` is not a variable, so nothing is
/// inferred from it) and turns out FALSE once `?F` is solved from a later argument is a definite
/// mismatch: the declaration is REJECTED with `TypeMismatch` located where that comparison was
/// made (the argument `zero`), not listed among undetermined metavariables — and never dropped
/// because the comparison that postponed it had already returned.
#[test]
fn a_postponed_comparison_that_turns_out_false_is_reported() {
    let src = format!(
        "{PRE}
data Bool : Type 0 where
  true false : Bool

abbrev app2 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
app2 t f = zero

abbrev allTrue : (n : ℕ) → Bool
allTrue n = true

abbrev bad : ℕ
bad = app2 zero allTrue

abbrev good : ℕ
good = app2 true allTrue
"
    );
    let (bad, good) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("bad"), get("good"))
    });
    // good: ?F zero ≟ Bool waits, ?F := λ n. Bool from the second argument, the first now holds
    assert!(
        good.errors.is_empty() && good.obligations.is_empty(),
        "{good:?}"
    );
    assert_eq!(good.status, Status::Admitted, "{good:?}");
    // bad: the same wait, but ?F := λ n. Bool makes the first `ℕ ≟ Bool` — false: an error at
    // the argument whose check had waited, not an "unsolved" entry
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert!(bad.obligations.is_empty(), "{bad:?}");
    assert_eq!(bad.errors.len(), 1, "{bad:?}");
    let e = &bad.errors[0];
    assert_eq!(e.kind, EK::TypeMismatch, "{bad:?}");
    assert!(e.message.finding().contains("does not hold"), "{bad:?}");
    let at = &src[e.span.start as usize..e.span.end as usize];
    assert_eq!(at, "zero", "located at the waiting argument: {bad:?}");
}

/// The same through a BOUNDARY obligation: a λ's endpoint against a path type's, postponed on
/// `?F` and false once it is solved — reported as `BoundaryMismatch` at the λ's body, exactly as the same
/// mistake is when `F` is learned first (the waiting constraint keeps the kind its comparison
/// would have used).
#[test]
fn a_postponed_boundary_comparison_keeps_its_kind() {
    let src = format!(
        "{PRE}
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev k : {{F : ℕ → ℕ}} → Path ℕ (F zero) zero → ((n : ℕ) → Path ℕ (F n) (F n)) → ℕ
k p q = zero

abbrev k2 : {{F : ℕ → ℕ}} → ((n : ℕ) → Path ℕ (F n) (F n)) → Path ℕ (F zero) zero → ℕ
k2 q p = zero

abbrev waited : ℕ
waited = k (λ i. zero) (λ n i. suc n)

abbrev direct : ℕ
direct = k2 (λ n i. suc n) (λ i. zero)
"
    );
    let (waited, direct) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("waited"), get("direct"))
    });
    for d in [&waited, &direct] {
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        let at = &src[d.errors[0].span.start as usize..d.errors[0].span.end as usize];
        assert_eq!(at, "zero", "{d:?}");
    }
}

/// A path constructor's case that one clause makes, or one case of an `elim` expression, is refused, where it misses a face, at its body and not at the whole
/// clause. The clause's variables are in scope at the body, and a hole there shows the goal; a whole clause is no place for a term.
/// So too beneath a later argument's match, in a `mutual` block, and where the comparison was decided late. A case that several clauses make has no one
/// body, and is refused at the first of them, whole. (What the message quotes need not fit at the body: the first text's case is quoted as a function of
/// proofs of its index equations.)
#[test]
fn a_boundary_refusal_at_a_path_constructors_case_points_at_the_clauses_body() {
    const DATA: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
";
    for (text, name, at) in [
        (
            "data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev p : D false → ℕ
p (df n) = suc n
p (dl n i) = n
",
            "p",
            "n",
        ),
        (
            "data D : Bool → Type 0 where
  dn dm : D false
data N : Type 0 where
  nz : N
  ns : N → N
  np : (x : N) (i : 𝕀) → N [ i = 0 ↦ ns x | i = 1 ↦ x ]

abbrev w : D false → N → ℕ
w dn nz = zero
w dm nz = zero
w dn (ns x) = suc (w dn x)
w dm (ns x) = w dm x
w dn (np x i) = w dn x
w dm (np x i) = w dm x
",
            "w",
            "w dn x",
        ),
        (
            "mutual
  data XA : Type 0 where
    a0 : ℕ → XA
    ap : (k : ℕ) (i : 𝕀) → XA [ i = 0 ↦ a0 k | i = 1 ↦ a0 k ]
  data XB : Type 0 where
    b0 : XA → XB
    bq : (k : ℕ) (i j : 𝕀) → XB [ i = 0 ↦ b0 (ap k j) | i = 1 ↦ b0 (ap k j) | j = 0 ↦ b0 (a0 k) | j = 1 ↦ b0 (a0 k) ]
  data XC : Type 0 where
    c0 : XB → XC
    cp : (k : ℕ) (i : 𝕀) → XC [ i = 0 ↦ c0 (bq k i i) | i = 1 ↦ c0 (b0 (a0 k)) ]
abbrev mutual
  hb : XB → ℕ
  hb (b0 x) = ha x
  hb (bq k i j) = k
  hc : XC → ℕ
  hc (c0 y) = hb y
  hc (cp k i) = suc k
  ha : XA → ℕ
  ha (a0 k) = k
  ha (ap k i) = k
",
            "hc",
            "suc k",
        ),
        (
            "data Vc : ℕ → Type 0 where
  vz : Vc zero
  vs : (m : ℕ) → Vc m → Vc (suc m)
data T (n : ℕ) : Type 0 where
  c : T n
  p : (w : Vc n) (i : 𝕀) → T n [ i = 0 ↦ c | i = 1 ↦ c ]

abbrev f : T (suc zero) → Bool → Bool
f c true = true
f c false = true
f (p w i) true = false
f (p w i) false = true
",
            "f",
            "f (p w i) true = false",
        ),
        (
            "data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev parity : S¹ → ℕ
parity = elim [ base ↦ zero | loop i ↦ suc zero ]
",
            "parity",
            "suc zero",
        ),
    ] {
        let src = format!("{DATA}{text}");
        let decls = with(&src, |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == name).expect(name);
        let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
        assert_eq!(&src[e.span.start as usize..e.span.end as usize], at, "{name}: {e:?}");
    }
}

/// What is compared at a path constructor's case is the compiled case. Where that is a function of the clause's other arguments, `λ a. suc a`, it is no term for
/// the clause's body, where the refusal stands. So the refusal quotes the two sides at those arguments, in the clause's own variables (formerly
/// it quoted the λs, and a further sentence, "In plain terms: …", said the same again). Nothing is offered: antt rebuilds no case to see whether
/// the required value would mend this one.
#[test]
fn a_case_that_is_a_function_of_other_arguments_is_quoted_at_them() {
    const DATA: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data D : Type 0 where
  df : ℕ → D
  dl : (n : ℕ) (i : 𝕀) → D [ i = 0 ↦ df n | i = 1 ↦ df n ]
data Susp : Type 0 where
  north south : Susp
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]

";
    // (the function; the face; the body as it computes there and as it must be)
    for (text, face, sides) in [
        (
            "abbrev f : ℕ → D → ℕ\nf a (df n) = a\nf a (dl n i) = suc a\n",
            "i = 0",
            ["suc a", "a"],
        ),
        (
            "abbrev f : D → ℕ → ℕ\nf (df n) b = suc b\nf (dl n i) b = b\n",
            "i = 0",
            ["b", "suc b"],
        ),
        (
            "abbrev f : (A : Type 0) → ℕ → ℕ → D → ℕ\nf A k a (df n) = suc n\nf A k a (dl n i) = n\n",
            "i = 0",
            ["n", "suc n"],
        ),
        (
            "abbrev f : D → ℕ × ℕ → ℕ\nf (df n) (a , b) = a\nf (dl n i) (a , b) = suc a\n",
            "i = 0",
            ["suc a", "a"],
        ),
        (
            "abbrev f : Susp → ℕ → ℕ\nf north k = k\nf south k = suc k\nf (merid b i) k = k\n",
            "i = 1",
            ["k", "suc k"],
        ),
        (
            "abbrev f : D → ℕ\nf (df n) = suc n\nf (dl n i) = n\n",
            "i = 0",
            ["n", "suc n"],
        ),
        (
            "abbrev f : Susp → ℕ\nf north = zero\nf south = suc zero\nf (merid b i) = zero\n",
            "i = 1",
            ["0", "1"],
        ),
    ] {
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == "f").expect("f");
        let e =
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
        let listed: Vec<String> = (e.message.found().iter())
            .filter(|part| matches!(part, crate::message::Part::Term(_)))
            .map(|part| part.print().into_text())
            .collect();
        // (the fourth is the type at which the two are compared)
        assert_eq!(listed[..3], [face, sides[0], sides[1]], "{text}");
        assert_eq!(listed.len(), 4, "{text}");
        let said = e.words();
        assert!(!said.contains("In plain terms"), "{text}: {said}");
    }
}

/// To form the sentence in plain terms leaves alone what the refusal left for the session to work out after the task: the clause in front of the message,
/// "computed as far as they go, …". In the first three texts, which have index equations and whose faces want different values, that clause was being lost while
/// antt rebuilt the case around the required value. The last two have no equation. In all five the clause stands, found and required the
/// right way round.
#[test]
fn the_sentence_in_plain_terms_leaves_the_refusals_computed_sides_alone() {
    const DATA: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp : Type 0 where
  north south : Susp
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]
data Di : Bool → Type 0 where
  dn ds : Di false
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]
abbrev inc : ℕ → ℕ
inc n = suc n

";
    for (text, holds) in [
        (
            "abbrev k : Di false → ℕ → ℕ\nk dn a = inc a\nk ds a = a\nk (dm c i) a = a\n",
            ": on the face `i = 0` the case `k (dm c i) a` gives",
        ),
        (
            "abbrev k : Di false → ℕ\nk dn = inc zero\nk ds = zero\nk (dm c i) = zero\n",
            "computed as far as they go, the two values differ only where one has `0` (found) and the other has `1` (required): on the face `i = 0` the case `k (dm c i)` gives",
        ),
        (
            "abbrev k : ℕ → Di false → ℕ\nk a dn = inc a\nk a ds = a\nk a (dm c i) = a\n",
            "computed as far as they go, the two values differ only where one has `a` (found) and the other has `(suc a)` (required): on the face `i = 0` the case `k a (dm c i)` gives",
        ),
        (
            "abbrev k : ℕ → Susp → ℕ\nk a north = inc a\nk a south = a\nk a (merid c i) = a\n",
            "computed as far as they go, the two values are `a` (found) and `suc a` (required): on the face `i = 0` the case `k a (merid c i)` gives `a`, where `inc a` is wanted",
        ),
        (
            "abbrev k : Susp → ℕ → ℕ\nk north a = inc (inc a)\nk south a = inc a\nk (merid c i) a = a\n",
            "computed as far as they go, the two values are `a` (found) and `suc (suc a)` (required): on the face `i = 0` the case `k (merid c i) a` gives `a`",
        ),
    ] {
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let e =
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
        let said = e.words();
        assert!(said.contains(holds), "{text}: {said}");
        assert!(
            said.contains("computed as far as they go, the two values "),
            "{text}: {said}"
        );
    }
}

/// Why the case is never rebuilt around what a face requires, to see whether that value would mend it. The value has the body's type on that
/// face alone. In the first text the family is ℕ on one face and ℕ → ℕ on the other, and a case rebuilt around `0` is ill-typed: held against the other face it
/// broke an invariant of the kernel's, and a plain refusal became an internal error. In the second a `_` of a sibling clause stands on a face: the rebuilt case
/// gave it a value, from a term that nobody wrote, and a refusal of that came first. The third and fourth are those two with index equations, where antt did rebuild
/// until that decision. In the fifth, with equations too, it said "with `0` written instead this case is admitted", and `0` written there is refused.
#[test]
fn the_sentence_in_plain_terms_rebuilds_nothing() {
    const DATA: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Susp : Type 0 where
  north south : Susp
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]
data Di : Bool → Type 0 where
  dn ds : Di false
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]

";
    for text in [
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → Susp → Type 0
T p north = ℕ
T p south = ℕ → ℕ
T p (merid b i) = p i
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → (x : Susp) → T p x
k p north = zero
k p south = λ n. n
k p (merid b i) = coe 0 i (j. p j) (suc zero)
",
        "abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = Bool
abbrev second : (n : ℕ) → T n → ℕ
second n t = n
abbrev k : ℕ → Susp → ℕ
k a north = zero
k a south = second _ true
k a (merid c i) = suc zero
",
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → Di false → Type 0
T p dn = ℕ
T p ds = ℕ → ℕ
T p (dm c i) = p i
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → (x : Di false) → T p x
k p dn = zero
k p ds = λ n. n
k p (dm c i) = coe 0 i (j. p j) (suc zero)
",
        "abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = Bool
abbrev second : (n : ℕ) → T n → ℕ
second n t = n
abbrev k : ℕ → Di false → ℕ
k a dn = zero
k a ds = second _ true
k a (dm c i) = suc zero
",
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ ℕ ]) → Di false → Type 0
T p dn = ℕ
T p ds = ℕ
T p (dm c i) = p i
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ ℕ ]) → (x : Di false) → T p x
k p dn = zero
k p ds = zero
k p (dm c i) = coe 0 i (j. p j) (suc zero)
",
    ] {
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let kinds: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        assert_eq!(kinds, [EK::BoundaryMismatch], "{text}: {:?}", d.errors);
        let said = d.errors[0].words();
        assert!(!said.contains("is admitted"), "{text}: {said}");
    }
}

/// Two refusals with index equations that get no sentence in plain terms. In the first a blank is still open in a face's value: the cause is the
/// blank's universe, so "the value written here is the right one" would be false. In the second the equations are taken in front of the cube, and the two values are plain.
#[test]
fn nothing_is_said_in_plain_terms_with_a_blank_open_in_a_face_or_of_another_face() {
    const DATA: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool

";
    for text in [
        "data Di : Bool → Type 0 where
  dn ds : Di false
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]
data Big : Type 2 where
  big : Type 1 → Big
abbrev Ar {ℓ} : Type (ℓ + 1) → Type 2 → Type ((ℓ + 1) ⊔ 2)
Ar A B = A → B
abbrev k : ℕ → Di false → Type 2
k a dn = Ar _ Big
k a ds = ℕ → Big
k a (dm c i) = ℕ → Big
",
        "data W : ℕ → Type 0 where
  cw : (n : ℕ) → W n
  dw : W zero
  pw : (i : 𝕀) → W zero [ i = 0 ↦ cw zero | i = 1 ↦ dw ]
abbrev k : W zero → ℕ
k (cw n) = suc n
k dw = zero
k (pw i) = suc zero
",
    ] {
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let e =
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
        assert!(
            e.words().contains("on the face `i = "),
            "{text}: {}",
            e.words()
        );
        for e in &d.errors {
            assert!(
                !e.words().contains("In plain terms"),
                "{text}: {}",
                e.words()
            );
        }
    }
}

/// The body's value is too large to be shown, so the sentence in plain terms would have the one term, what the case must be; and the refusal quotes that
/// already. Nothing is added then. (The text of fixtures/surface/reject/hits/BoundaryRefusalTooLargeToPrint.)
#[test]
fn nothing_is_said_in_plain_terms_that_only_says_the_required_term_again() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev m5 : S¹ → ℕ
m5 base = zero
m5 (loop i) = go (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))))))))))
  where
  go : ℕ → ℕ
  go zero = suc zero
  go (suc n) = add (go n) (go n)
";
    let decls = with(src, |c| c.decls.clone());
    let d = decls.iter().find(|d| d.name == "m5").expect("m5");
    let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
    let said = e.words();
    assert!(said.contains("where `0` is wanted"), "{said}");
    assert!(!said.contains("In plain terms"), "{said}");
}

/// Where the case's own match carries index equations, the sentence in plain terms was there already. Its face and its two terms are listed as terms too.
#[test]
fn the_terms_of_the_plain_sentence_are_listed_where_the_match_has_index_equations() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data D : Bool → Type 0 where
  dt : D true
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]

abbrev p : D false → ℕ
p (df n) = suc n
p (dl n i) = n
";
    let decls = with(src, |c| c.decls.clone());
    let d = decls.iter().find(|d| d.name == "p").expect("p");
    let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
    let listed: Vec<String> = (e.message.found().iter())
        .filter(|part| matches!(part, crate::message::Part::Term(_)))
        .map(|part| part.print().into_text())
        .collect();
    assert_eq!(listed.len(), 6, "{listed:?}");
    assert_eq!(listed[3..], ["ℕ", "n", "suc n"], "{listed:?}");
    assert!(
        e.message.finding().ends_with("what is written computes to `n`, and there it must be `suc n` (both taken with this match's index equations proved by `refl`)"),
        "{}",
        e.words()
    );
}

/// A hole that such a case's faces wait for, here in the point's clause: the comparison with the faces waits, at the case's body, and so does what stands for the
/// case meanwhile, at its clause. The goal lists
/// the clause alone, which holds the body: to list both would say one thing twice, and a printed goal shows five texts at most.
#[test]
fn a_goal_lists_a_path_constructors_case_that_waits_for_it_once() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data I2 : Type 0 where
  pt : ℕ → I2
  seg : (n : ℕ) (i : 𝕀) → I2 [ i = 0 ↦ pt n | i = 1 ↦ pt n ]

abbrev f : I2 → ℕ
f (pt n) = ?a
f (seg n i) = suc n
";
    let decls = with(src, |c| c.decls.clone());
    let d = decls.iter().find(|d| d.name == "f").expect("f");
    let g = d.goals.first().expect("a goal");
    let listed: Vec<&str> = g.waiting.iter().map(|w| &*w.text).collect();
    assert_eq!(listed, ["f (seg n i) = suc n"], "{:?}", d.errors);
}

/// A boundary refusal at a λ points at the λ's written body, however many binders the λ has: those that it names are in scope there, so the face and
/// the two terms in the message can be pasted at the place.
#[test]
fn a_boundary_refusal_at_a_lambda_points_at_its_body() {
    let src = format!(
        "{PRE}
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev off : (n : ℕ) → Path ℕ n (suc n)
off = λ m j. suc m

abbrev square : (n : ℕ) → (i j : 𝕀) → ℕ [ j = 1 ↦ zero ]
square n = λ i j. n
"
    );
    let decls = with(&src, |c| c.decls.clone());
    for (name, body, face) in [("off", "suc m", "`j = 0`"), ("square", "n", "`j = 1`")] {
        let d = decls.iter().find(|d| d.name == name).expect("decl");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        let at = &src[d.errors[0].span.start as usize..d.errors[0].span.end as usize];
        assert_eq!(at, body, "{d:?}");
        assert!(d.errors[0].words().contains(face), "{d:?}");
    }
}

/// Where a λ or a clause binds more than the cube's dimensions, `λ k i. e` at a path between paths, the outer cube compares whole paths, and the refusal points at `e`, past
/// both binders. It quotes the two sides at the further binders, so that on that face each has the type of the place. Past a
/// pattern nothing is applied.
#[test]
fn a_boundary_refusal_past_further_binders_quotes_the_sides_at_them() {
    let src = format!(
        "{PRE}
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev rfl : (n : ℕ) → Path ℕ n n
rfl n = λ _. n

back : (n : ℕ) → Path ℕ n n → Path ℕ n n
back n p = p

abbrev by-lambda : (n : ℕ) → Path (Path ℕ n n) (back n (rfl n)) (rfl n)
by-lambda n = λ k i. n

abbrev by-clause : (n : ℕ) → Path (Path ℕ n n) (back n (rfl n)) (rfl n)
by-clause n k i = n

abbrev by-function : (n : ℕ) → Path (ℕ → ℕ) (λ m. suc m) (λ m. m)
by-function n = λ k m. m

abbrev by-pattern : Path (ℕ × ℕ → ℕ) (λ p. suc p.0) (λ p. p.0)
by-pattern = λ k (a , b). a
"
    );
    let decls = with(&src, |c| c.decls.clone());
    for (name, what, found, required) in [
        ("by-lambda", "this λ's body", "n", "back n (rfl n) i"),
        ("by-clause", "this clause's body", "n", "back n (rfl n) i"),
        ("by-function", "this λ's body", "m", "suc m"),
    ] {
        let d = decls.iter().find(|d| d.name == name).expect("decl");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        let said = d.errors[0].words();
        let wanted = format!(
            "on the face `k = 0` {what} is `{found}`, but the extension (path) type requires `{required}` there"
        );
        assert!(said.contains(&wanted), "{name}: {said}");
    }
    let d = decls.iter().find(|d| d.name == "by-pattern").expect("decl");
    assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
    let said = d.errors[0].words();
    assert!(said.contains("requires `λ p. suc p.0` there"), "{said}");
}

/// The same, with both argument orders side by side (a type argument that is itself another
/// application's undetermined metavariable): each order is admitted.
#[test]
fn the_level_of_a_type_argument_is_found_in_either_argument_order() {
    let src = format!(
        "{PRE}
abbrev pair {{ℓ}} : {{A : Type ℓ}} → A → A → A
pair a b = a

abbrev nl : {{A : Type 0}} → List A
nl = nil

abbrev cn : {{A : Type 0}} → A → List A → List A
cn x xs = cons x xs

abbrev p1 : List ℕ
p1 = pair nl (cn zero nl)

abbrev p2 : List ℕ
p2 = pair (cn zero nl) nl
"
    );
    let (p1, p2) = with(&src, |c| {
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        (get("p1"), get("p2"))
    });
    for d in [&p1, &p2] {
        assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
    }
}

// ---- chained solutions are shared (spec §5.7) --------------------

const PAIR_TEST: &str = "\
data Unit : Type 0 where
  tt : Unit
data Bool : Type 0 where
  true false : Bool
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
Pair A B = (P : Type ℓ) → (A → B → P) → P
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
dup a = λ P p. p a a
";

fn dups(n: usize) -> String {
    let lets = String::from_iter((1..=n).map(|k| format!("let x{k} = dup x{} in ", k - 1)));
    format!("let x0 = tt in {lets}x0")
}

/// Kovács's `pairTest` shape: each `dup`'s implicit is solved to `Pair` of the previous one's, twice. Written as a tree, the term doubles at each level.
#[test]
fn chained_solutions_are_written_once_each() {
    let text = |n| format!("{PAIR_TEST}abbrev t : Unit\nt = {}\n", dups(n));
    grows_less_than(6, [20, 80], Status::Admitted, text);
    let (nf, made) = with(&text(10), |c| {
        (
            c.normal_form("t"),
            c.decls.last().expect("t").auxiliary.len(),
        )
    });
    assert_eq!((nf.expect("nf").trim(), made), ("tt", 0));
}

/// A long literal's lengths (`cons {n = ?nᵢ} …` with `?nᵢ := suc ?nᵢ₊₁`): the kernel admits each `suc` once.
#[test]
fn a_literals_chained_lengths_are_admitted_once_each() {
    grows_less_than(6, [500, 2000], Status::Admitted, |n| {
        let nest = |of: &str, last: &str| format!("{}{last}{}", of.repeat(n), ")".repeat(n));
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)\n\
             abbrev len : ℕ\nlen = {}\nabbrev v : Vec ℕ len\nv = {}\n",
            nest("suc (", "zero"),
            nest("cons zero (", "nil")
        )
    });
}

/// Zonking walks each elimination spine to its head ONCE: a flat application `f z … z` of n
/// arguments under an inserted implicit — so that the declaration IS zonked — must not walk to
/// the head from every one of its n `App` nodes (65,536 arguments 6.7 s, 262,144 of them 115 s
/// where the same spine with no metavariable around takes 0.4 s and 1.7 s); the nodes of a
/// spine whose head is not a metavariable are remembered. Processor time, least of three: 4× the
/// arguments may cost at most 10× the time.
#[test]
fn a_flat_spine_under_an_inserted_implicit_zonks_in_linear_time() {
    fn src(n: usize) -> String {
        let names: Vec<String> = (0..n).map(|i| format!("y{i}")).collect();
        format!(
            "{PRE}abbrev T : Type 0\nT = ({} : ℕ) → ℕ\nabbrev t : (f : T) → ℕ\nt f = id (f{})\n",
            names.join(" "),
            " zero".repeat(n)
        )
    }
    fn run(n: usize) -> std::time::Duration {
        antt_terms::with_large_stack(move |_| {
            let s = src(n);
            let started = super::OnCpu::start();
            let c = check_file(&s, antt_terms::StackBudget::UNLIMITED);
            let took = started.elapsed();
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(d.status, Status::Admitted, "{n}: {d:#?}");
            took
        })
    }
    let (n, large_n) = (10_000, 40_000);
    let small = (0..3).map(|_| run(n)).min().expect("runs");
    let large = (0..3).map(|_| run(large_n)).min().expect("runs");
    assert!(
        large < small * 10,
        "[needs a calm machine] {n} arguments took {small:?} but {large_n} took {large:?} — more than 10×, so not linear"
    );
}

/// In `id id … id pt` the universe of each `id`'s implicit argument waits for each later `id`. What only waits again costs nothing by the size of the argument's type.
#[test]
fn a_universe_obligation_that_only_waits_again_does_not_scan_its_type() {
    grows_less_than(6, [200, 800], Status::Admitted, |d| {
        format!(
            "abbrev id {{ℓ}} : {{A : Type ℓ}} → A → A\nid a = a\n\ndata Pt : Type 0 where\n  pt : Pt\n\n\
             abbrev idCtx : (x y : Pt) → Pt\nidCtx = λ x y. {}pt\n",
            "id ".repeat(d)
        )
    });
}

/// Each binder's type writes a level that was left to inference, and each later blank has it in its context.
#[test]
fn a_binders_type_is_walked_once_for_all_the_blanks_beneath_it() {
    grows_less_than(6, [250, 1000], Status::Admitted, |d| {
        let binders: String = (0..d).map(|k| format!("(p{k} : Eq pt pt) → ")).collect();
        format!(
            "abbrev Eq {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\nEq {{A = A}} a b = Id A a b\n\ndata Pt : Type 0 where\n  pt : Pt\n\n\
             abbrev T : Type 0\nT = {binders}Pt\n"
        )
    });
}

/// The same chain under a definition by clauses, whose check of the clauses reads it too.
#[test]
fn a_chain_of_solutions_in_a_clause_is_shared_too() {
    grows_less_than(6, [20, 80], Status::Admitted, |n| {
        format!(
            "{PAIR_TEST}abbrev pm : Bool → Unit\npm true = {}\npm false = tt\n",
            dups(n)
        )
    });
}

/// A `let` that stands where no type is expected hands back its body's type as the value it is.
/// It does not read the type back and evaluate it again at every `let` of the chain, since a value
/// that is a graph reads back as a tree: 344,458 elaboration steps here against 49,546. What is left
/// is `y`'s own type, which has to be written where no `x` is in scope.
#[test]
fn a_let_with_no_expected_type_does_not_read_its_bodys_type_back() {
    let src = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev toy : (A : Type 0) (f : A → A → A) (e : (x : A) → x ≡ x) (a : A) → A
toy A f e a = let y = (let x1 = f a a in let x2 = f x1 x1 in let x3 = f x2 x2 in let x4 = f x3 x3 in let x5 = f x4 x4 in let x6 = f x5 x5 in let x7 = f x6 x6 in let x8 = f x7 x7 in let x9 = f x8 x8 in let x10 = f x9 x9 in let x11 = f x10 x10 in let x12 = f x11 x11 in e x12) in a
";
    let c: Checked =
        antt_terms::with_large_stack(move |_| check_file(src, antt_terms::StackBudget::UNLIMITED));
    let d = c.decls.iter().find(|d| d.name == "toy").expect("toy");
    assert_eq!(d.status, Status::Admitted, "{d:#?}");
    assert!(
        d.steps.elaboration < 100_000,
        "elaboration steps {}",
        d.steps.elaboration
    );
}

/// Kovács's `idTest` — `id id … id zero`, `id {ℓ} : {A : Type ℓ} → A → A` — solves every
/// implicit before its universe level is known (the chain's level is determined last). The
/// sort obligation of each solution ("universe of the solution ≡ ?ℓₖ") was once asked
/// of its FULL zonk, because the solved metavariables it reaches have recorded types naming a
/// then-open level, and the full zonk of a chain of solutions each naming the next twice is a
/// tree of 2ⁿ nodes: depth 20 took 9.4 M elaboration steps, depth 21 met the default limit (this
/// test, in its first form, pinned that the limit FIRES there). Now the
/// obligation is asked of the folded terms — the kernel types a folded solution from its recorded
/// type, reading its level through the task's level solutions — and the
/// chain is linear: ≈71 elaboration steps per `id`. Pinned: both depths admitted far under a
/// small limit, and depth 40 costs under twice depth 24's steps. (That the step limit bounds the
/// elaborator's zonk passes at all is the next test's to pin.)
#[test]
fn id_chains_elaborate_in_linear_steps_under_a_small_limit() {
    let mut steps = Vec::new();
    for depth in [24usize, 40] {
        let src = format!("{PRE}\nabbrev t : ℕ\nt = {}zero\n", "id ".repeat(depth));
        let c = antt_terms::with_large_stack(move |stack| {
            crate::session::check_file_with(
                &src,
                crate::session::CheckOptions::under(
                    antt_terms::store::Limits::on(stack).with_max_steps(200_000),
                ),
            )
        });
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(d.status, Status::Admitted, "depth {depth}: {d:#?}");
        assert!(
            d.steps.elaboration < 10_000 && d.steps.kernel < 10_000,
            "depth {depth}: {} elaboration / {} kernel steps",
            d.steps.elaboration,
            d.steps.kernel
        );
        steps.push(d.steps.elaboration);
        for other in c.decls.iter().filter(|d| d.name != "t") {
            assert_eq!(other.status, Status::Admitted, "{other:#?}");
        }
    }
    assert!(
        steps[1] < 2 * steps[0],
        "idTest is not linear: depth 24 {} steps, depth 40 {}",
        steps[0],
        steps[1]
    );
}

/// The surface form of the concern `tests/unify.rs` pins at unit level: `?M : Type 1` is solved unchecked to `Zv ?a ?y`; `?a : ?P tt`
/// is solved while `?P` is still open (a non-pattern `?P tt ≡ Bool` keeps it so), so `?a`'s
/// recorded type is headed by an unsolved metavariable — unfit, watching nothing. When `?M`'s
/// universe obligation re-runs, the folded inference cannot type `?a`'s position and nothing
/// would wake the obligation again: it asks the full zonk there and then and REPORTS the universe
/// mismatch at the obligation's site (`k (λ x. tt) _`) — not leaving it to
/// the kernel's admission of the whole declaration. The `Type 0` twin is admitted.
#[test]
fn an_unfit_obligation_with_nothing_to_wake_it_is_answered_at_its_site() {
    let src = |universe: u32| {
        format!(
            "\
data Unit : Type 0 where
  tt : Unit
data Bool : Type 0 where
  true false : Bool
data Sing (A : Type 0) (x : A) : Type 0 where
  wrap : Sing A x
abbrev sg : {{A : Type 0}} → (x : A) → Sing A x
sg x = wrap
abbrev k : {{M : Type {universe}}} → (M → Unit) → M → M
k f m = m
abbrev outer : {{P : Unit → Type 0}} {{a : P tt}} {{y : Unit}} → (Z : P tt → Unit → Type 0) → (m : Z a y) → Sing (Z a y) m → ((u : Unit) → P u) → Unit
outer Z m s d = tt
abbrev test : (Zv : Bool → Unit → Type 0) (rv : Zv true tt) (dv : Unit → Bool) → Unit
test Zv rv dv = outer Zv (k (λ x. tt) _) (sg rv) dv
"
        )
    };
    let pick = |c: &Checked| {
        c.decls
            .iter()
            .find(|d| d.name == "test")
            .cloned()
            .expect("test")
    };
    let ok = with(&src(0), pick);
    assert_eq!(ok.status, Status::Admitted, "{ok:#?}");
    let bad = with(&src(1), pick);
    assert_eq!(bad.status, Status::Rejected, "{bad:#?}");
    assert_eq!(
        bad.errors[0].kind,
        EK::TypeMismatch,
        "the universe mismatch is the ELABORATOR's, at the obligation — {:?}",
        bad.errors[0]
    );
}

/// A chain of aliases, `D1 n = D2 n = … = E2 (big sixteen k) n`, has a large neighbor before the implicit argument. `D1 (suc ?n)` against `D1 (suc zero)` finds `?n`
/// without comparing the two trees of 2¹⁶ leaves.
#[test]
fn an_implicit_beneath_a_chain_of_aliases_is_found_without_its_large_neighbor() {
    let depth = 66;
    let chain: String = (1..=depth)
        .rev()
        .map(|i| {
            if i == depth {
                format!("abbrev D{i} : ℕ → Type 0\nD{i} n = E2 (big sixteen (elim c [ zero ↦ zero | suc k ↦ k ])) n\n")
            } else {
                format!("abbrev D{i} : ℕ → Type 0\nD{i} n = D{} n\n", i + 1)
            }
        })
        .collect();
    let src = |arg: &str| {
        let chain = &chain;
        format!(
            "{PRE}
pub data T : Type 0 where
  leaf : ℕ → T
  node : T → T → T
abbrev pub twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))
abbrev pub big : ℕ → ℕ → T
big zero k = leaf k
big (suc n) k = node (big n (twice k)) (big n (suc (twice k)))
abbrev pub sixteen : ℕ
sixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
pub c : ℕ
c = zero
pub data E2 (t : T) (n : ℕ) : Type 0 where
  inE2 : E2 t n
pub data En (n : ℕ) : Type 0 where
  inEn : En n
{chain}
abbrev pub mk : {{n : ℕ}} → D1 (suc n) → En n
mk w = inEn
abbrev pub w0 : D1 (suc zero)
w0 = inE2
abbrev pub «use» : En zero
«use» = mk {arg}w0
"
        )
    };
    let run = |s: String| {
        antt_terms::with_large_stack(move |stack| {
            crate::session::check_file_with(
                &s,
                crate::session::CheckOptions::under(
                    antt_terms::store::Limits::on(stack).with_max_steps(20_000),
                ),
            )
        })
    };
    for arg in ["{n = zero} ", ""] {
        let c = run(src(arg));
        let d = c.decls.iter().find(|d| d.name == "use").expect("use");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert!(d.steps.elaboration + d.steps.kernel < 500, "{:?}", d.steps);
    }
}

/// A definition is not injective in its levels, so two calls at levels that are not yet equal are unfolded. `F {ℓ} n` counts the leaves of a tree of 2ⁿ leaves at level ℓ, and nothing
/// outside it determines the level. Written, the two calls are equal at sight; omitted, the limit stops the count, and the two types that are shown hold the level that is open.
#[test]
fn a_step_limit_met_while_unfolding_one_definition_at_two_levels_shows_the_open_level() {
    let src = |lvl: &str| {
        format!(
            "{PRE}
pub data Tr {{ℓ}} : Type ℓ where
  lf : Tr
  nd : Tr → Tr → Tr
abbrev pub grow {{ℓ}} : ℕ → Tr {{ℓ}}
grow zero = lf
grow (suc n) = nd (grow n) (grow n)
abbrev pub leaves {{ℓ}} : Tr {{ℓ}} → ℕ → ℕ
leaves lf k = suc k
leaves (nd a b) k = leaves a (leaves b k)
abbrev pub F {{ℓ}} : ℕ → ℕ
F n = leaves {{ℓ}} (grow {{ℓ}} n) zero
abbrev pub sixteen : ℕ
sixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
pub data E (n : ℕ) : Type 0 where
  inE : E n
abbrev pub mk {{ℓ}} : (n : ℕ) → E (F {{ℓ}} n)
mk n = inE
abbrev pub «use» : E (F {{0}} sixteen)
«use» = mk {lvl}sixteen
pub data E3 (n : ℕ) (A : Type 0) : Type 0 where
  inE3 : E3 n A
abbrev pub mk3 {{ℓ}} : {{A : Type 0}} (n : ℕ) → E3 (F {{ℓ}} n) A
mk3 n = inE3
abbrev pub use3 : E3 (F {{0}} sixteen) ℕ
use3 = mk3 {lvl}sixteen
abbrev pub use4 : E3 (F {{0}} sixteen) ℕ
use4 = mk3 {lvl}{{A = _}} sixteen
"
        )
    };
    let run = |s: String| {
        antt_terms::with_large_stack(move |stack| {
            crate::session::check_file_with(
                &s,
                crate::session::CheckOptions::under(
                    antt_terms::store::Limits::on(stack).with_max_steps(20_000),
                ),
            )
        })
    };
    // written: one head, the spines agree, admitted well under the limit
    let c = run(src("{0} "));
    let d = c.decls.iter().find(|d| d.name == "use").expect("use");
    assert_eq!(d.status, Status::Admitted, "{d:#?}");
    assert!(d.steps.elaboration < 2_000, "{}", d.steps.elaboration);
    // omitted: `F {?ℓ} sixteen` against `F {0} sixteen` are two heads to the machine; both are
    // unfolded, so is `leaves` inside them, `grow` is evaluated to feed it, the tree is built, and
    // the limit stops it — naming `F` and the level of `mk` (whence `F`'s)
    let c = run(src(""));
    let d = c.decls.iter().find(|d| d.name == "use").expect("use");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    let e = &d.errors[0];
    assert_eq!(
        e.kind,
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        "{e:?}"
    );
    for name in ["use", "use3", "use4"] {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let said = d.errors[0].message.finding();
        assert!(
            said.contains("F {?ℓ0} sixteen") && said.contains("the level argument {ℓ} of `mk"),
            "{said}"
        );
    }
}

/// What the three tests below share: unary numbers, a path type that is a definition with a level and an implicit argument, `rfl`.
const NUMBERS_AND_PATHS: &str = "
infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
n + zero = n
n + suc m = suc (n + m)
abbrev pow2 : ℕ → ℕ
pow2 zero = suc zero
pow2 (suc n) = pow2 n + pow2 n
abbrev five : ℕ
five = suc (suc (suc (suc (suc zero))))
abbrev ten : ℕ
ten = five + five
abbrev Id {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Id {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev rfl {ℓ} : {A : Type ℓ} {a : A} → Id a a
rfl {a = a} = λ i. a
";

fn checked_within(src: String, steps: u64) -> crate::session::Checked {
    antt_terms::with_large_stack(move |stack| {
        crate::session::check_file_with(
            &src,
            crate::session::CheckOptions::under(
                antt_terms::store::Limits::on(stack).with_max_steps(steps),
            ),
        )
    })
}

/// A refusal at the step limit does not offer as a possible cause what is found at once, and it shows the two types with what was found:
/// `p = rfl` at a false equation of two large numbers.
#[test]
fn a_step_limit_blames_nothing_that_was_solved_at_once_and_shows_the_types_as_solved() {
    let large = "suc (suc (suc (suc (suc (suc (ten + five))))))";
    let c = checked_within(
        format!(
            "{PRE}{NUMBERS_AND_PATHS}abbrev p : Id (pow2 ({large})) (pow2 (suc (suc (suc (suc (suc (ten + five)))))))\np = rfl\n"
        ),
        500_000,
    );
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    let e = &d.errors[0];
    assert_eq!(
        e.kind,
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        "{e:?}"
    );
    let said = e.message.finding();
    assert!(!said.contains("possible cause"), "{said}");
    assert!(
        said.contains(&format!(
            "that text's own type is `Id (pow2 ({large})) (pow2 ({large}))`, each as it stood"
        )),
        "{said}"
    );
    assert!(!said.contains('?'), "{said}");
}

/// … and it shows their numbers in digits, so that two large sums that differ in one numeral are told apart at the first check. (The same
/// report: `2 ^ 20 + 2731 ≡ 2 ^ 20 + 2730` by `refl` was stopped at the limit, "which reads like a slow proof and not like a wrong
/// number".) Written out as successors, the first numeral alone is longer than a print may be. So the two prints were cut alike, and
/// the refusal fell back on the types as they stood when the comparison began: `Id {?ℓ1} ?1 ?2 ?2`, and no word on a difference.
#[test]
fn a_step_limit_shows_the_types_as_solved_with_their_numbers_in_digits() {
    let c = checked_within(
        format!(
            "{PRE}{NUMBERS_AND_PATHS}abbrev wrong : Id (pow2 (ten + ten) + five + 2731) (pow2 (ten + ten) + five + 2730)\nwrong = rfl\n"
        ),
        500_000,
    );
    let d = c.decls.iter().find(|d| d.name == "wrong").expect("wrong");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    let e = &d.errors[0];
    assert_eq!(
        e.kind,
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        "{e:?}"
    );
    let said = e.message.finding();
    assert!(!said.contains('?'), "{said}");
    assert!(
        said.contains("the two types differ only where one has `2730` (expected)")
            && said.contains("and the other has `2731` (that text's own)"),
        "{said}"
    );
}

/// What a refusal at `steps` steps says of the declaration `name` of `{PRE}{NUMBERS_AND_PATHS}{text}`, and the two calls that it has
/// as data.
fn stopped_comparing(text: &str, name: &str, steps: u64) -> (String, Option<[String; 2]>) {
    let c = checked_within(format!("{PRE}{NUMBERS_AND_PATHS}{text}"), steps);
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    let e = &d.errors[0];
    assert_eq!(
        e.kind,
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        "{e:?}"
    );
    assert!(!format!("{:?}", d.notes).contains("internal:"), "{d:#?}");
    // (the count of steps that the two calls took is written `N`)
    let said = e.message.finding();
    let said = match said.split_once("did not finish in ") {
        Some((before, after)) => {
            let after = after.trim_start_matches(|c: char| c.is_ascii_digit());
            format!("{before}did not finish in N{after}")
        }
        None => said,
    };
    (said, e.unfolded_first())
}

/// … and it says which two calls of one definition the comparison had gone on to compute, because it did not find their arguments
/// equal: the first such pair whose comparison a second run cannot finish, the expected side first. The two are in
/// the words and, as data, on the error.
#[test]
fn a_step_limit_shows_the_first_two_calls_that_the_comparison_went_on_to_compute() {
    for (text, name, [one, other]) in [
        // two sums that differ in a numeral
        (
            "abbrev wrong : Id (pow2 (ten + ten) + 2731) (pow2 (ten + ten) + 2730)\nwrong = rfl\n",
            "wrong",
            ["pow2 (ten + ten) + 2730", "pow2 (ten + ten) + 2731"],
        ),
        // the difference lies under a definition, which the two types show by its name
        (
            "abbrev m : ℕ\nm = pow2 21\nabbrev p : Id m (pow2 20)\np = rfl\n",
            "p",
            ["pow2 20", "pow2 21"],
        ),
        // it stands beside two blanks that are still open, so that nothing is said of where the two types differ
        (
            "pub record Owes (t r b : ℕ) : Type 0 where\n  pub owes : Id (t + r) b\n\
             abbrev pub start : (k : ℕ) → Owes (pow2 k) (pow2 k) (pow2 (suc k))\nstart k = record { owes = rfl }\n\
             abbrev pub «use» : {t b : ℕ} → Owes t (pow2 21) b → ℕ\n«use» h = zero\nabbrev pub bad : ℕ\nbad = «use» (start 20)\n",
            "bad",
            ["pow2 21", "pow2 20"],
        ),
        // a blank under a function that looks at it: not `dbl (pow2 20)` and `dbl ?0`, which the kernel finds different at once, but the
        // two calls around them, into which the steps go
        (
            "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
             abbrev same : (t : ℕ) → Id (dbl t + pow2 20) (dbl t + pow2 20)\nsame t = rfl\n\
             abbrev stuck : Id (dbl (pow2 20) + pow2 20) (dbl (pow2 20) + pow2 20)\nstuck = same _\n",
            "stuck",
            ["dbl (pow2 20) + pow2 20", "dbl ?0 + pow2 20"],
        ),
        // not the two types over again, `P 1` and `P 2`, on which the first attempt fails; and in a declaration with no blank at all,
        // whose comparisons are otherwise the kernel's own
        (
            "abbrev P : ℕ → Type 0\nP n = Id (pow2 (n + 20)) (pow2 (n + 20))\nabbrev x : P 1 → P 2\nx h = h\n",
            "x",
            ["pow2 (2 + 20)", "pow2 (1 + 20)"],
        ),
        // not the two calls of `id`, which has three arguments on one side and two on the other: none was compared
        (
            "abbrev p : Id (id {A = ℕ → ℕ} (λ x. x + pow2 20) five) (id (pow2 20 + ten))\np = rfl\n",
            "p",
            ["pow2 20 + ten", "five + pow2 20"],
        ),
    ] {
        let (said, calls) = stopped_comparing(text, name, 1_000_000);
        assert!(
            said.contains(&format!(
                "it stopped while comparing two types, and had gone on to compute `{one}` and `{other}`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps ("
            )),
            "{said}"
        );
        assert_eq!(calls, Some([one.to_string(), other.to_string()]), "{said}");
    }
}

/// … leaving out pairs whose comparison comes back: the steps did not go there. The second argument of `Owes`
/// differs as written, and that attempt is the first to fail. The mistake is in the third. `2 + 3` and `3 + 2`: as first built, the
/// refusal showed those two, and advised a lemma. `ign 1 (pow2 20)` and `ign 2 (pow2 20)`, for an `ign` that drops its first
/// argument: huge to write out, which was the next test tried, and equal to conversion in a few steps.
#[test]
fn a_step_limit_leaves_out_two_calls_whose_comparison_comes_back() {
    for (own, expected) in [("2 + 3", "3 + 2"), ("ign 1 (pow2 20)", "ign 2 (pow2 20)")] {
        let text = format!(
            "abbrev pub ign : ℕ → ℕ → ℕ\nign b n = n\npub record Owes (t c r b : ℕ) : Type 0 where\n  pub owes : Id (t + r) b\n\
             abbrev pub start : (k : ℕ) → Owes (pow2 k) ({own}) (pow2 k) (pow2 (suc k))\nstart k = record {{ owes = rfl }}\n\
             abbrev pub «use» : {{t b : ℕ}} → Owes t ({expected}) (pow2 21) b → ℕ\n«use» h = zero\nabbrev pub bad : ℕ\nbad = «use» (start 20)\n"
        );
        let (said, calls) = stopped_comparing(&text, "bad", 400_000);
        assert!(
            said.contains("gone on to compute `pow2 21` and `pow2 20`: the first two calls"),
            "{said}"
        );
        assert_eq!(
            calls,
            Some(["pow2 21".to_string(), "pow2 20".to_string()]),
            "{said}"
        );
    }
}

/// Solutions that nest 4,096 coercions along one line of 256 parameters: the line is written out for each, and that counts as the task's memory,
/// once, however many parts and questions repeat it. A question that is kept with its answer counts besides.
#[test]
fn what_is_written_for_the_kernel_counts_as_memory() {
    let (ps, tts) = (
        String::from_iter((0..256).map(|k| format!("p{k} "))),
        "tt ".repeat(256),
    );
    let calls = |k, n| format!("{}x{}", format!("f{k} (").repeat(n), ")".repeat(n));
    let step = |k: usize, n| format!("((x : T) → Eq T (f{} x) ({}))", k + 1, calls(k, n));
    let src = format!(
        "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  zero : N\n  suc : N → N\n\n\
         data X ({ps}: B) : N → Type 0 where\n  mk : X {ps}zero\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rf : Eq A a a\n\nabbrev T : Type 0\nT = X {tts}zero\n\n\
         chain : {{f0 f1 f2 f3 : T → T}} → {} → {} → {} → ((x : T) → Eq T (f0 x) (tcoe 0 1 (i. X {tts}) x)) → B\n\
         chain e0 e1 e2 e3 = tt\n\nk : {{A : Type 0}} → A → B → B\nk a b = b\n\n",
        step(2, 16),
        step(1, 16),
        step(0, 16),
    );
    let large = "chain (λ x. rf) (λ x. rf) (λ x. rf) (λ x. rf)";
    let helper = |g| format!("    {g} : B → B\n    {g} tt = k e ff\n    {g} ff = k e tt\n");
    let helpers = ["g", "h", "j"].map(helper).concat();
    antt_terms::with_large_stack(move |stack| {
        let last = |text: String, bytes| {
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let options = crate::session::CheckOptions::under(limits);
            let c = crate::session::check_file_with(&format!("{src}{text}"), options);
            c.decls.into_iter().last().expect("a declaration")
        };
        let many = |bytes| last(format!("many : B\nmany = {large}\n"), bytes);
        let over =
            format!("over : Eq B ({large}) tt → B → B\nover e b = g (h (j b))\n  where\n{helpers}");
        let over = last(over, 1 << 25);
        assert!(over.errors.is_empty(), "{:?}", over.errors);
        let [kept, small] = [large, "tt"].map(|it| {
            let (two, close) = ("two (".repeat(19), ")".repeat(19));
            let text = format!(
                "abbrev two : N → N\ntwo zero = zero\ntwo (suc n) = suc (suc (two n))\n\n\
                 abbrev wind : N → B → B\nwind zero b = b\nwind (suc n) b = wind n b\n\n\
                 record I (v : B) : Type 0 where\n  it : B\n\nby : (v : B) → ⦃i : I v⦄ → B\nby v ⦃i⦄ = i.it\n\n\
                 asks : (e : Eq B ({it}) tt) (b : B) → ⦃i : I (k e b)⦄ → B\n\
                 asks e b ⦃i⦄ = by (k e (wind ({two}suc zero{close}) b))\n"
            );
            let asks = last(text, antt_terms::store::Limits::DEFAULT_MAX_BYTES);
            assert!(asks.errors.is_empty(), "{:?}", asks.errors);
            asks.memory.elaboration_peak_charged_bytes
        });
        // (four times 2 MiB, and those 2 MiB)
        assert!(kept - small >= 10 << 20, "{kept} {small}");
        let free = many(antt_terms::store::Limits::DEFAULT_MAX_BYTES);
        assert!(free.errors.is_empty(), "{:?}", free.errors);
        assert!(free.memory.elaboration_peak_charged_bytes >> 23 != 0);
        let said = many(1 << 22).errors[0].message.finding();
        assert!(
            said.contains("outgrew the memory limit") && !said.contains("in the check of"),
            "{said}"
        );
    });
}

/// … nor two calls in whose trial another limit than the steps' ended the run: "did not finish in N steps" would be untrue of them.
/// The true equation of the test before last, with steps enough and little memory: the first run stops at the
/// memory limit inside the comparison, and so does the trial, which computes the same.
#[test]
fn a_limit_on_memory_shows_no_calls() {
    let src = format!(
        "{PRE}{NUMBERS_AND_PATHS}abbrev p : Id (pow2 20 + five) (five + pow2 20)\np = rfl\n"
    );
    let c = antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        crate::session::check_file_with(
            &src,
            crate::session::CheckOptions::under(
                limits.with_max_steps(100_000_000).with_max_bytes(1 << 23),
            ),
        )
    });
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let e = &d.errors[0];
    assert_eq!(
        e.kind,
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        "{e:?}"
    );
    let said = e.message.finding();
    assert!(
        said.contains("outgrew the memory limit")
            && said.contains("it stopped while comparing two types"),
        "{said}"
    );
    assert!(
        !said.contains("gone on to compute") && e.unfolded_first().is_none(),
        "{said}"
    );
    assert!(!format!("{:?}", d.notes).contains("internal:"), "{d:#?}");
}

/// Each of the first arguments of `M` is a sum on one side and the same sum commuted on the other: an attempt fails on each, and each
/// comparison comes back. (Each is a sum of its own: one that came again would be found computed.) Small ones leave the
/// steps for the two calls that hold the mistake. Larger ones use the run's steps up, and the pair at which they ended is not shown.
#[test]
fn a_step_limit_shows_no_calls_whose_trial_would_be_cut_short() {
    for (pairs, power, shown) in [(8, 8, true), (14, 9, true), (28, 10, false)] {
        let names = (0..pairs)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let more = |i: usize| format!("({}five{})", "suc (".repeat(i), ")".repeat(i));
        let sums = |sum: &dyn Fn(String) -> String| {
            let all: Vec<String> = (0..pairs).map(|i| sum(more(i))).collect();
            all.join(" ")
        };
        let expected = sums(&|n| format!("({n} + pow2 {power})"));
        let own = sums(&|n| format!("(pow2 {power} + {n})"));
        let text = format!(
            "record M ({names} r : ℕ) : Type 0 where\n  m : Id r r\nabbrev mkM : ({names} r : ℕ) → M {names} r\n\
             mkM {names} r = record {{ m = rfl }}\nabbrev bad : M {expected} (pow2 21)\nbad = mkM {own} (pow2 20)\n"
        );
        let (said, calls) = stopped_comparing(&text, "bad", 1_000_000);
        let the_mistake = ["pow2 21".to_string(), "pow2 20".to_string()];
        assert_eq!(
            calls,
            shown.then_some(the_mistake),
            "{pairs} {power}: {said}"
        );
        assert_eq!(
            said.contains("gone on to compute"),
            shown,
            "{pairs} {power}: {said}"
        );
    }
}

/// … and where the two belong to a comparison that had been put off and was being run again, the place of its text:
/// the first `rfl` of the last line, whose comparison waits for `F`, which the second one solves.
#[test]
fn a_step_limit_tells_the_place_of_two_calls_of_a_comparison_that_was_put_off() {
    let text = "abbrev g : ℕ → ℕ → ℕ\ng x n = x + pow2 n\nabbrev gg : ℕ → ℕ → ℕ\ngg n p = g n 19\n\
                abbrev use2 : {F : ℕ → ℕ → ℕ} → ((m : ℕ) → Id (F m zero) (g m 20)) → ((n p : ℕ) → Id (F n p) (gg n p)) → ℕ\n\
                use2 a b = zero\nabbrev q : ℕ\nq = use2 (λ m. rfl) (λ n p. rfl)\n";
    let line = format!("{PRE}{NUMBERS_AND_PATHS}{text}").lines().count();
    let (said, calls) = stopped_comparing(text, "q", 400_000);
    assert!(
        said.contains(&format!(
            "and had gone on to compute `g m 20` and `g m 19`, in a comparison that it had put off and was running again, about the text at {line}:16–{line}:19: the first two calls of one definition"
        )),
        "{said}"
    );
    assert_eq!(calls, Some(["g m 20".to_string(), "g m 19".to_string()]));
}

/// … and of a pair with a blank in it, which blank was open: a lemma is no remedy for that. All that are open in the two calls are named:
/// `g3` drops its first argument, so of `same _ _` it is the second blank that matters.
/// A blank is looked for in the two terms, not in their print: a name may hold a `?` (`even?`).
#[test]
fn a_step_limit_says_of_two_calls_with_a_blank_that_the_blank_was_open() {
    let text = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
                abbrev same : (t : ℕ) → Id (dbl t + pow2 20) (dbl t + pow2 20)\nsame t = rfl\n\
                abbrev stuck : Id (dbl (pow2 20) + pow2 20) (dbl (pow2 20) + pow2 20)\nstuck = same _\n";
    let (said, _) = stopped_comparing(text, "stuck", 1_000_000);
    assert!(
        said.contains(
            "`dbl (pow2 20) + pow2 20` and `dbl ?0 + pow2 20`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps (`?0` in them was still open: write it first, and antt can compare their arguments; if other arguments differ, the mistake may be there)"
        ) && !said.contains("a lemma can say so"),
        "{said}"
    );
    let two = "abbrev g3 : ℕ → ℕ → ℕ → ℕ\ng3 a b n = b + pow2 n\nabbrev same : (s t : ℕ) → Id (g3 s t 20) (g3 s t 20)\nsame s t = rfl\n\
               abbrev stuck : Id (g3 7 5 20) (g3 7 5 20)\nstuck = same _ _\n";
    let (said, _) = stopped_comparing(two, "stuck", 400_000);
    assert!(
        said.contains("gone on to compute `g3 7 5 20` and `g3 ?0 ?1 20`: the first two calls")
            && said.contains("(`?0`, `?1` in them were still open: write them first, and antt can compare their arguments; if other arguments differ, the mistake may be there)"),
        "{said}"
    );
    let named = "abbrev even? : ℕ → ℕ → ℕ\neven? x n = x + pow2 n\nabbrev p : Id (even? five 20) (even? five 21)\np = rfl\n";
    let (said, _) = stopped_comparing(named, "p", 400_000);
    assert!(
        said.contains(
            "gone on to compute `even? five 21` and `even? five 20`: the first two calls"
        ) && said.contains("a lemma can say so")
            && !said.contains("was still open"),
        "{said}"
    );
}

/// … of a true equation too, if it is too costly to compute: the sentence says what antt did, and not that the text is wrong. Here its
/// advice fits: the two calls are equal by the commutativity of `◌+◌`, which a lemma can say.
#[test]
fn a_step_limit_shows_the_two_calls_of_a_true_equation_too() {
    let (said, calls) = stopped_comparing(
        "abbrev p : Id (pow2 20 + five) (five + pow2 20)\np = rfl\n",
        "p",
        400_000,
    );
    let [one, other] = ["five + pow2 20", "pow2 20 + five"];
    assert!(
        said.contains(&format!(
            "`{one}` and `{other}`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps (calls with different arguments can still be equal: if these two should be, a lemma can say so without computing them; if they should not, the mistake may be there)"
        )),
        "{said}"
    );
    assert_eq!(calls, Some([one.to_string(), other.to_string()]));
}

/// … nor two calls that only conversion sees as calls of one definition. `T` and `T'` match on their argument, so `T (five + pow2 20)` and
/// `T' (ten + pow2 20)`, unfolded, are each a call of `◌+◌` with an eliminator waiting on it. That attempt fails, and both are costly.
#[test]
fn a_step_limit_shows_no_calls_that_nobody_wrote() {
    let text = "abbrev T : ℕ → ℕ\nT zero = zero\nT (suc n) = suc (T n)\nabbrev T' : ℕ → ℕ\nT' zero = zero\nT' (suc n) = suc (T' n)\n\
                abbrev p : Id (T (five + pow2 20)) (T' (ten + pow2 20))\np = rfl\n";
    let (said, calls) = stopped_comparing(text, "p", 400_000);
    assert!(
        said.contains("it stopped while comparing two types")
            && !said.contains("gone on to compute"),
        "{said}"
    );
    assert_eq!(calls, None, "{said}");
}

/// Two calls that together take more than 600 bytes are quoted where every surface shows each whole and the message keeps its end;
/// else their definition is named, where the message keeps its end with that. The data has both calls. In each text the two calls stand under two
/// definitions, which the two types show by their names, so that the message has room. (What is said where it has none:
/// `session::compared_tests`.)
#[test]
fn a_step_limit_quotes_two_long_calls_or_names_their_definition() {
    let began = "it stopped while comparing two types, and had gone on to compute ";
    let text = |call: &dyn Fn(u32) -> String| {
        format!(
            "abbrev lv {{ℓ}} : {{A : Type ℓ}} → A → ℕ → ℕ → ℕ\nlv a x y = x + y\n\
             abbrev m : ℕ\nm = {}\nabbrev n : ℕ\nn = {}\nabbrev wrong : Id m n\nwrong = rfl\n",
            call(2731),
            call(2730)
        )
    };
    let sum = |powers: usize| vec!["pow2 20"; powers].join(" + ");
    for (what, text, definition) in [
        (
            "some 370 bytes each",
            text(&|k| format!("{} + {k}", sum(37))),
            None,
        ),
        // (a quoted span of over 1,224 bytes loses its middle)
        (
            "some 1,330 bytes each",
            text(&|k| format!("{} + {k}", sum(133))),
            Some("◌+◌"),
        ),
        (
            "a level argument after the name",
            text(&|k| format!("lv zero ({}) {k}", sum(133))),
            Some("lv"),
        ),
        (
            "each cut at the display's cap for one term",
            text(&|k| format!("{} + {k}", sum(480))),
            Some("◌+◌"),
        ),
    ] {
        let (said, calls) = stopped_comparing(&text, "wrong", 400_000);
        let [one, other] = calls.expect("the two calls are in the data, however long");
        assert!(
            one.len() + other.len() > crate::report::CALLS_WORTH_SHOWING,
            "{what}: {one}"
        );
        let the_two = definition.map_or_else(
            || format!("`{one}` and `{other}`"),
            |d| format!("two calls of `{d}` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at 4096 bytes)"),
        );
        assert!(
            said.contains(&format!(
                "{began}{the_two}: the first two calls of one definition"
            )),
            "{what}: {said}"
        );
        assert!(crate::report::keeps_its_end(&said), "{what}: {said}");
        let cut = one.ends_with(antt_text::print::CUT_MARKER);
        assert_eq!(cut, what.starts_with("each cut"), "{what}: {one}");
    }
}

/// The room for two long calls is what the WHOLE message leaves, with all that it says before the comparison. The two types grow here, by a definition's name, until
/// the calls no longer fit.
#[test]
fn two_long_calls_get_the_room_that_the_whole_message_leaves() {
    let sum = vec!["pow2 20"; 110].join(" + ");
    let mut told = std::collections::BTreeSet::new();
    for longer in (0..=1200).step_by(100) {
        let m = format!("m{}", "x".repeat(longer));
        let text = format!(
            "abbrev {m} : ℕ\n{m} = {sum} + 2731\nabbrev n : ℕ\nn = {sum} + 2730\nabbrev wrong : Id {m} n\nwrong = rfl\n"
        );
        let (said, calls) = stopped_comparing(&text, "wrong", 400_000);
        let [one, other] = calls.expect("the two calls are in the data, however long");
        let way = if said.contains(&format!("`{one}` and `{other}`")) {
            "quoted"
        } else if said.contains("too long to quote here") {
            "named"
        } else {
            "not told"
        };
        assert!(
            way == "not told" || crate::report::keeps_its_end(&said),
            "{longer}, {way}: {said}"
        );
        told.insert(way);
    }
    assert!(
        told.contains("quoted") && told.contains("named"),
        "{told:?}"
    );
}

/// … but nothing where no attempt on two calls of one definition fails: `num (pow2 20)` against `pow2 20`, two definitions. The
/// refusal reads as it did, and the run that looks for such an attempt ends by itself.
#[test]
fn a_step_limit_shows_no_calls_where_no_attempt_failed() {
    let text = "abbrev num : ℕ → ℕ\nnum zero = zero\nnum (suc n) = suc (num n)\nabbrev p : Id (num (pow2 20)) (pow2 20)\np = rfl\n";
    let (said, calls) = stopped_comparing(text, "p", 400_000);
    assert!(
        said.contains("it stopped while comparing two types")
            && !said.contains("gone on to compute"),
        "{said}"
    );
    assert_eq!(calls, None);
}

/// A chain of definitions hands `{x}` down between two large numbers. Left out, it costs no more than written: neither number is counted out for want of it.
#[test]
fn a_blank_that_is_handed_down_between_two_numbers_costs_little() {
    let c = checked_within(a_blank_handed_down_between_two_numbers(), 50_000_000);
    let [written, inferred] = ["written", "inferred"].map(|name| {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        d.steps.elaboration + d.steps.kernel
    });
    assert!(
        inferred < written + written / 4,
        "{inferred} against {written}"
    );
}

/// Two calls are unfolded, and a large sum is counted out, for want of `{x}`: the report has a row for it, and a note says what to write. There is no
/// row for what a header or a look-up leaves out, and no note beside a hole.
#[test]
fn a_long_wait_has_a_row_and_a_note() {
    let src = format!(
        "{PRE}{NUMBERS_AND_PATHS}abbrev k : ℕ\nk = suc (suc (suc (suc ten)))\n\
         abbrev F : ℕ → ℕ → Type 0\nF x n = Id (x + pow2 n) zero → ℕ\n\
         lem : {{x : ℕ}} → F x k → ℕ\nlem f = zero\n\
         inferred : F five k → ℕ\ninferred f = lem f\n\
         written : F five k → ℕ\nwritten f = lem {{x = five}} f\n\
         holed : F five k → ℕ × ℕ\nholed f = (lem f, ?)\n\
         data Box (t : F five k → ℕ) : Type 0 where\n\
         mod _ (c : Box (λ f. lem f)) where\n  inside : ℕ\n  inside = zero\n\
         record C (A : Type 0) : Type 0 where\n  v : ℕ\n\
         instance abbrev it : {{x : ℕ}} → C (F x k)\nit = record {{ v = zero }}\n\
         need : ⦃c : C (F five k)⦄ → ℕ\nneed = zero\nfound : ℕ\nfound = need\n"
    );
    let c = checked_within(src.clone(), 50_000_000);
    let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
    let rows = |name: &str| {
        of(name)
            .spent
            .iter()
            .flat_map(|it| it.solved_late.clone())
            .collect::<Vec<_>>()
    };
    let ([(what, at, steps)], [(noted_at, note)]) =
        (&rows("inferred")[..], &of("inferred").notes[..])
    else {
        panic!("{:#?}", of("inferred"))
