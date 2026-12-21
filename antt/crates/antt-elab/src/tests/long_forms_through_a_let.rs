// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `vin` and `vproj` are printed through a typed `let` where the text does not fix their V type, and so is an `hcom`
//! where antt synthesizes a type.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, check_file};

const PRE: &str = "\
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Prim.Path B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Prim.Path C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

same : {T : Type 0} → T → T
same x = x

";

fn with<R: Send + 'static>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRE}{text}");
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// What a definition's normal form reads. No type is expected of the whole there, so nothing gives `vin` its V type, and the type of the λ's
/// variable `g` is not fixed.
#[test]
fn each_is_printed_through_a_typed_let() {
    let shown = with(
        "abbrev un : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
un A B e i g = vproj i g e

abbrev gl : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
gl A B e i a = vin i a (e.0 a)

-- a level parameter and a variable are spelled like the name that the `let` would have
abbrev gx {x} : (T : Type x) (A B : Type 0) (e : Eqv A B) (i : 𝕀) (x' : A) → V i A B e
gx T A B e i x' = vin i x' (e.0 x')
",
        |c| ["un", "gl", "gx"].map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))),
    );
    assert_eq!(
        shown,
        [
            "λ A B e. λ (i : 𝕀). λ g. vproj i (let x : V i A B e = g in x) e",
            "λ A B e. λ (i : 𝕀). λ a. let x : V i A B e = vin i a (e.0 a) in x",
            "λ T A B e. λ (i : 𝕀). λ x'. let x'' : V i A B e = vin i x' (e.0 x') in x''",
        ]
    );
}

/// As an argument the `let` stands in parentheses. What the goal prints is then put in the goal's place, and is that type.
#[test]
fn a_vin_that_is_an_argument_stands_in_parentheses() {
    let goal = "Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)";
    let (shown, refused) = with(
        &format!(
            "g : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
g A B e i a = ?

back : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a)) → {goal}
back A B e i a b = b
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
            let shown = of("g").goals[0].goal.as_ref().expect("a goal's type");
            (shown.glued.clone(), of("back").errors.len())
        },
    );
    assert_eq!((shown.as_str(), refused), (goal, 0));
}

/// Each is read, also where no type is expected of it, and converts with the short form that one writes.
#[test]
fn each_is_read_back() {
    let refused = with(
        "v1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
v1 A B e i a = same (let x : V i A B e = vin i a (e.0 a) in x)

v2 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
  → Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)
v2 A B e i a b = b

w1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → Box (V i A B e → B) (λ g. vproj i g e)
  → Box (V i A B e → B) (λ g. vproj i (let x : V i A B e = g in x) e)
w1 A B e i b = b
",
        |c| -> Vec<(String, Vec<EK>)> {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for name in ["v1", "v2", "w1"] {
                assert!(c.decls.iter().any(|d| d.name == name), "{name}");
            }
            (c.decls.iter())
                .filter(|d| !d.errors.is_empty())
                .map(|d| {
                    (
                        d.name.clone(),
                        d.errors.iter().map(|e| e.kind.clone()).collect(),
                    )
                })
                .collect()
        },
    );
    assert_eq!(refused, []);
}

// ---- `fcoe` and `tcoe` ----

const MOVES: &str = "\
data U : Type 0 where
  u : U

";

/// The first error of each of `names`, as its kind and its words; `None` for one that is admitted.
fn refusals(text: &str, names: &'static [&'static str]) -> Vec<Option<(EK, String)>> {
    with(&format!("{MOVES}{text}"), move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (names.iter())
            .map(|name| {
                let d = c.decls.iter().find(|d| d.name == *name).expect(name);
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            })
            .collect()
    })
}

/// Each is read where it is written. `coe` at a data type with indices computes to the two. What `antt nf` prints of each of the three holds no
/// index in angle brackets, is admitted in the definition's place, and computes to the same.
#[test]
fn a_formal_and_a_total_coercion_are_read_and_their_prints_are_read_back() {
    const SIGNATURES: [&str; 3] = [
        "(A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A a → Box A b",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
    ];
    let normal_forms = |bodies: [String; 3]| {
        let text: String = (SIGNATURES.iter().zip(&bodies).enumerate())
            .map(|(k, (signature, body))| format!("d{k} : {signature}\nd{k} = {body}\n\n"))
            .collect();
        with(&text, |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            ["d0", "d1", "d2"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
                c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))
            })
        })
    };
    let written = normal_forms([
        "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x".to_string(),
        "λ A B P a x. tcoe 0 1 (i. Box (P i)) x".to_string(),
        "λ A B P a x. coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x".to_string(),
    ]);
    assert_eq!(
        written[..2],
        [
            "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x",
            // (nothing fixes the type of the λ's variable `x`)
            "λ A B P a x. tcoe 0 1 (i. Box (P i)) (let x' : Box (P 0) a = x in x')",
        ]
    );
    assert!(
        written[2].contains("fcoe 0 1 (") && written[2].contains("(tcoe 0 1 ("),
        "{}",
        written[2]
    );
    assert!(!written.iter().any(|nf| nf.contains('⟨')), "{written:?}");
    assert_eq!(normal_forms(written.clone()), written);
}

/// Where the text of what a `tcoe` moves fixes its type, no `let` is written: a goal prints the form as one writes it.
#[test]
fn a_total_coercion_of_a_variable_of_the_context_is_printed_as_one_writes_it() {
    let goal = "Box (Box B (coe 0 1 (i. P i) a)) (tcoe 0 1 (i. Box (P i)) x)";
    let shown = with(
        &format!(
            "g : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (x : Box A a) → {goal}
g A B P a x = ?
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let g = c.decls.iter().find(|d| d.name == "g").expect("declared");
            g.goals[0]
                .goal
                .as_ref()
                .expect("a goal's type")
                .glued
                .clone()
        },
    );
    assert_eq!(shown, goal);
}

/// A data type with two indices, the second's type over the first: the second lands where it is coerced along its type at the first one's
/// filler, as the kernel has it. A subtype's element is moved as its base's.
#[test]
fn a_total_coercion_moves_each_index_along_its_type() {
    let refused = refusals(
        "data Two (A : Type 0) (F : A → Type 0) : (a : A) → F a → Type 0 where
  two : (a : A) (b : F a) → Two A F a b

m : (P : Prim.Path (Type 0) U U) (F : (i : 𝕀) → P i → Type 0) (a : P 0) (b : F 0 a) → Two (P 0) (F 0) a b
  → Two (P 1) (F 1) (coe 0 1 (i. P i) a) (coe 0 1 (i. F i (coe 0 i (j. P j) a)) b)
m P F a b x = tcoe 0 1 (i. Two (P i) (F i)) x

s : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (y : Box A a) (x : Box A a [ 0 = 0 ↦ y ])
  → Box B (coe 0 1 (i. P i) a)
s A B P a y x = tcoe 0 1 (i. Box (P i)) x
",
        &["m", "s"],
    );
    assert_eq!(refused, [None, None]);
}

/// What the kernel would refuse, or its evaluator take on trust, is refused where it is written, in the author's terms.
#[test]
fn a_formal_or_total_coercion_that_does_not_fit_is_refused() {
    let refused = refusals(
        "f1 : U → U
f1 x = fcoe 0 1 (i. U) x

f2 : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
f2 A B P a x = fcoe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x

f3 : (A : Type 0) → A → A
f3 A a = fcoe 0 1 (i. A) a

f4 : (A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A b → Box A b
f4 A a b p x = fcoe 0 1 (i. Box A (p i)) x

f5 : (A : Type 0) (a : A) → Box A a → Box A a
f5 A a x = fcoe 0 1 (i. _) x

t1 : (A : Type 0) (a : A) → A
t1 A a = tcoe 0 1 (i. Box A) a

t2 : U → U
t2 x = tcoe 0 1 (i. U) x

t3 : (A : Type 0) (a : A) → Box A a → Box A a
t3 A a x = tcoe 0 1 (i. Box A a) x

t4 : (A B : Type 0) (a : A) → Box A a → U
t4 A B a x = tcoe 0 1 (i. Box B) x

t5 : (A : Type 0) (a : A) → Box A a
t5 A a = tcoe 0 1 (i. Box A) (same _)

t6 : (A : Type 0) (a : A) → Box A a → Box A a
t6 A a x = tcoe 0 1 (i. Box _) x

abbrev pick : {T : Type 1} → T → T
pick x = x

t7 : (A : Type 0) (a : A) → Box A a → Box A a
t7 A a x = tcoe 0 1 (i. pick _) x

data Q : U → Type 0 where
  q : (x : U) → Q x
  l : (x : U) (i : 𝕀) → Q x [ i = 0 ↦ coe 0 1 (z. Q x) (q x) | i = 1 ↦ q x ]

data R : U → Type 0 where
  r : (x : U) → R x
  m : (x : U) (i : 𝕀) → R x [ i = 0 ↦ tcoe 0 1 (z. R) (r x) | i = 1 ↦ r x ]
",
        &[
            "f1", "f2", "f3", "f4", "f5", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "Q", "R",
        ],
    );
    let wanted = [
        (
            EK::ExpectedDataType,
            "an `fcoe` moves between the indices of a data type, and `U` has none",
        ),
        (
            EK::TypeMismatch,
            "an `fcoe` keeps the parameters of `Box` fixed, but this line is `Box (P i) (coe 0 i (j. P j) a)`, and with its parameters at `i = 0` it would be `",
        ),
        (
            EK::ExpectedDataType,
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this is `A`",
        ),
        // (the mismatch of any term that is checked)
        (EK::TypeMismatch, ""),
        (
            EK::ExpectedDataType,
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this line is not yet determined here",
        ),
        (
            EK::ExpectedDataType,
            "a `tcoe` moves an element of a data type that has indices, but this has type `A`",
        ),
        (EK::ExpectedDataType, "and `U`, the type of this, has none"),
        (
            EK::ExpectedDataType,
            "give its parameters alone; this line comes to `Box A a`",
        ),
        (
            EK::TypeMismatch,
            "what this `tcoe` moves has type `Box A a`, but the line begins at `Box B a`",
        ),
        (EK::ExpectedDataType, "has a type not yet determined here"),
        (
            EK::CannotInfer,
            "it is not yet determined here whether that is where the line begins",
        ),
        (
            EK::ExpectedDataType,
            "the line of this `tcoe` is `Box` applied to its parameters, but this line is not yet determined here",
        ),
        (EK::NotASignature, "`coe` is not among the forms of a face"),
        (EK::NotASignature, "`tcoe` is not among the forms of a face"),
    ];
    assert_eq!(refused.len(), wanted.len());
    let wrong: Vec<_> = (refused.iter().zip(wanted).enumerate())
        .filter(|(_, (found, (kind, words)))| {
            !(found.as_ref()).is_some_and(|(k, said)| k == kind && said.contains(words))
        })
        .map(|(k, (found, _))| (k, found))
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// While it is open whether a parameter varies, a metavariable stands for the `fcoe`, and nothing computes with it. Nothing decides the blank
/// here: at `0` and at `1` it is no pattern. So the declaration is withheld for the blank, and nothing else is said of it.
#[test]
fn a_formal_coercion_waits_while_a_blank_stands_among_its_parameters() {
    let found = with(
        "data Ph (A : Type 0) (B : Type 0) : A → Type 0 where
  ph : (a : A) → Ph A B a

w : (A B : Type 0) (a b : A) (p : Prim.Path A a b) → Ph A B a → Ph A B b
w A B a b p x = fcoe 0 1 (i. Ph A _ (p i)) x
",
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "w").expect("w");
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            (d.status, said)
        },
    );
    assert_eq!(found, (crate::session::Status::Unsolved, Vec::new()));
}

/// The V type that is written is held to the term's own: so the form still tells two terms apart.
#[test]
fn another_v_type_than_the_terms_is_refused() {
    let kinds = with(
        "w2 : (A B : Type 0) (e e' : Eqv A B) (i : 𝕀) (g : V i A B e) → Box B (vproj i (let x : V i A B e' = g in x) e')
w2 A B e e' i g = ?
",
        |c| {
            let d = c.decls.iter().find(|d| d.name == "w2").expect("w2");
            d.errors.iter().map(|e| e.kind.clone()).collect::<Vec<_>>()
        },
    );
    assert_eq!(kinds, [EK::TypeMismatch]);
}

const STUCK: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev t : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ
t p i = pred (hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ])
";

/// antt synthesizes the type of an `elim`'s scrutinee, and only checks a composition. So a composition that is stuck there is printed with
/// its type, and the print is read back as the same term.
#[test]
fn a_composition_that_is_a_scrutinee_is_printed_through_a_typed_let() {
    let shown = with(STUCK, |c| c.normal_form("t").expect("t"));
    assert_eq!(
        shown,
        "λ p. λ (i : 𝕀). elim (let x : ℕ = hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ] in x) as (λ x. ℕ) [ zero ↦ zero | suc n ↦ n ]"
    );
    let pasted =
        format!("{STUCK}\nabbrev back : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ\nback = {shown}\n");
    let (errors, again) = with(&pasted, |c| {
        let back = c.decls.iter().find(|d| d.name == "back").expect("back");
        (back.errors.len(), c.normal_form("back").expect("back"))
    });
    assert_eq!((errors, again), (0, shown));
}

/// `AT` stands where the second argument of `pj` does. While that is read, `pj`'s implicit `A` and `x` are still open, and the coercion in
/// the type that is expected of it has computed to a composition at `A`.
