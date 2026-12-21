// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an implicit argument is printed for a reader of the surface language: written `{x = t}`, or left out
//! where a printed argument determines it exactly; and a head's level arguments likewise. So two terms that
//! read alike in one context are definitionally equal, but for what an introduction form has from the type that is expected of it.
//! That what is printed reads back to the term that was printed is tested over whole libraries in
//! `crates/antt/tests/printed_types_read_back.rs`.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| {
        crate::elab::read_again::BY_THE_RULE.set(true);
        f(&check_file(&src, antt_terms::StackBudget::UNLIMITED))
    })
}

/// The first goal of `name`: its context, and its type as stated (without the normal form after it).
fn goal(c: &Checked, name: &str) -> (String, String) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
    let ty = d.goals[0].goal_text();
    let stated = ty.split("  (unfolded").next().expect("a first part");
    (d.goals[0].context_text(), stated.trim_end().to_string())
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  [] : List A
  cons : A → List A → List A

Same : {A : Type 0} → A → A → Type 0
Same x y = ℕ

none : {A : Type 0} → List A
none = []

Both : {A B : Type 0} → A → (ℕ → B) → Type 0
Both a f = ℕ

At : (P : ℕ → Type 0) {a : ℕ} (x : P a) → Type 0
At P x = ℕ
";

/// The rule, case by case. Each printed type is then put back as the body of a declaration, and is admitted.
#[test]
fn an_implicit_argument_is_left_out_where_a_printed_argument_determines_it() {
    let cases = [
        // two variables: their types tell `A`
        ("(x y : ℕ) → Same x y", "x y", "Same x y"),
        // an application of a variable tells too, whatever stands beside it
        ("(f : ℕ → ℕ) → Same (f zero) zero", "f", "Same (f 0) 0"),
        // numbers, λs, tuples and a constructor whose fields leave a parameter open are checked against a type, and tell none
        ("Same zero zero", "", "Same {A = ℕ} 0 0"),
        (
            "Same (cons zero []) []",
            "",
            "Same {A = List ℕ} (cons 0 []) []",
        ),
        (
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
            "",
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
        ),
        ("(f : ℕ → ℕ) → Same f (λ n. n)", "f", "Same f (λ n. n)"),
        // a later argument tells too, if what comes before it can wait
        (
            "(x : ℕ) → Same [] (cons zero (cons x []))",
            "x",
            "Same [] (cons 0 (cons x []))",
        ),
        // so can a λ, unless it holds an `elim` or an update, and a tuple whose type has to compute first
        (
            "(Q : ℕ → Type 0) (S : Type 0) (l : List ℕ) → Fold {A = ℕ} {B = Type 0} (λ y h. Q y × h) S l",
            "Q S l",
            "Fold (λ y h. Q y × h) S l",
        ),
        (
            "(S : Type 0 × ℕ) (l : List ℕ) → Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
            "S l",
            "Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y as (λ x. Type 0 × ℕ) [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
        ),
        (
            "(n : ℕ) (l : List R) → Any {A = R} (λ w. Same (record w { a = n }) w) l",
            "n l",
            "Any {A = R} (λ w. Same (record w {a = n}) w) l",
        ),
        (
            "(t : Tag zero) (x : ℕ) → Of {n = zero} (x, x) t",
            "t x",
            "Of (x, x) t",
        ),
        // of two that could wait for each other one is written
        (
            "(x : Sig ℕ (λ _. Tag 1)) → Each {n = 1} {m = 1} x x",
            "x",
            "Each {n = 1} x x",
        ),
        // what the result type alone determines is always written; and such a call tells the `A` of the call around it
        (
            "Same (none {A = ℕ}) none",
            "",
            "Same (none {A = ℕ}) (none {A = ℕ})",
        ),
        // each position for itself: `a` tells `A`, and the λ does not tell `B`
        ("(a : ℕ) → Both a (λ n. n)", "a", "Both {B = ℕ} a (λ n. n)"),
        ("(a : ℕ) (f : ℕ → ℕ) → Both a f", "a f", "Both a f"),
        // an implicit position after an explicit one; `P a` determines `a` for the check, but not exactly: a `P` can forget it
        (
            "(P : ℕ → Type 0) (x : P zero) → At P x",
            "P x",
            "At P {a = 0} x",
        ),
    ];
    let pre = format!(
        "{PRE}
Fold : {{A : Type 0}} {{B : Type 1}} → (A → B → B) → B → List A → Type 0
Fold f z l = ℕ

Any : {{A : Type 0}} → (A → Type 0) → List A → Type 0
Any P l = ℕ

record R : Type 0 where
  a : ℕ
  b : ℕ
  c : ℕ

data Tag (n : ℕ) : Type 0 where
  tag : Tag n

abbrev El : ℕ → Type 0
El zero = ℕ × ℕ
El (suc n) = ℕ

Of : {{n : ℕ}} → El n → Tag n → Type 0
Of x t = ℕ

data Sig (A : Type 0) (B : A → Type 0) : Type 0 where

Each : {{n m : ℕ}} → Sig (El m) (λ _. Tag n) → Sig (El n) (λ _. Tag m) → Type 0
Each x y = ℕ
"
    );
    let mut src = pre.clone();
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} {pats} u = ?\n"));
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| {
                let (context, _) = goal(c, &format!("g{k}"));
                let mut lines = context.lines().map(str::trim);
                let line = lines.find_map(|line| line.strip_prefix("u : "));
                line.expect("u's line").to_string()
            })
            .collect::<Vec<String>>()
    });
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    assert_eq!(shown, want);
    let mut again = pre;
    for (k, ((ty, pats, _), printed)) in cases.iter().zip(&shown).enumerate() {
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        let arrow = if binders.is_empty() { "" } else { " → " };
        again.push_str(&format!(
            "\nabbrev back{k} : {binders}{arrow}Type 0\nback{k} {pats} = {printed}\n"
        ));
    }
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{again}\n{refused:?}");
}

/// Signatures that make two different terms read alike under a rule that asks only
/// that the first explicit argument whose declared type MENTIONS the implicit be a variable. In each, that type drops the
/// implicit at the use. Now each of the two terms shows it.
#[test]
fn what_no_printed_argument_determines_exactly_is_written() {
    let decls = "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Vec : ℕ → Type 0 where
  vnil : Vec zero
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

record Pt : Type 1 where
  car : Type 0
  pnt : car

data TR (R : Pt) : Type 0 where
  tr : TR R

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

at : (P : ℕ → Type 0) {a : ℕ} (x : P a) → ℕ
at P x = zero

abbrev K : Type 0 → Type 0
K A = ℕ

H : {A : Type 0} (x : K A) (y : List A) → Type 0
H x y = ℕ

abbrev F : ℕ → Type 0
F = elim [ zero ↦ ℕ | suc m ↦ ℕ ]

H2 : {n : ℕ} (x : F n) (y : Tg n) → Type 0
H2 x y = ℕ

H3 : {R : Pt} (x : R.car) (y : TR R) → Type 0
H3 x y = ℕ

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

H5 : {n : ℕ} (x : Vec (half n)) (y : Tg n) → Type 0
H5 x y = ℕ

abbrev Ap : (ℕ → Type 0) → ℕ → Type 0
Ap G n = G n

H12 : {a : ℕ} (x : Ap (λ _. ℕ) a) (y : Tg a) → Type 0
H12 x y = ℕ

H13 : {a b : ℕ} (x : Ap (λ _. ℕ) b) (y : Tg a) (z : Tg b) → Type 0
H13 x y z = ℕ

abbrev KN : ℕ → Type 0
KN n = ℕ

mod _ {n : ℕ} (x : KN n) where
  item : Tg n → Type 0
  item y = ℕ

H8 : {a : ℕ} (p : (i : 𝕀) → ℕ [ i = 0 ↦ half a ]) (y : Tg a) → Type 0
H8 p y = ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev Fam : ℕ → Type 0
Fam zero = ℕ
Fam (suc m) = ℕ → ℕ

H10 : {n : ℕ} (x : Vec (plus n n)) (f : Fam n) (y : Vec n) → Type 0
H10 x f y = ℕ

H7 : {A : Type 0} (x : K A) (f : A) (y : List A) → Type 0
H7 x f y = ℕ

data Pt2 (A : Type 0) (a : A) : Type 0 where
  pt2 : Pt2 A a

K2 : {A : Type 0} {z : A} (xs : List A) (p : Pt2 A z) → Type 0
K2 xs p = ℕ
";
    let cases = [
        // the two halves of ONE goal
        (
            "(k : ℕ) → at (λ _. ℕ) {a = zero} k ≡ at (λ _. ℕ) {a = suc zero} k",
            "k",
            "at (λ x. ℕ) {a = 0} k ≡ at (λ x. ℕ) {a = 1} k",
        ),
        (
            "(k : ℕ) → At (λ _. ℕ) {a = zero} k × At (λ _. ℕ) {a = suc zero} k",
            "k",
            "At (λ x. ℕ) {a = 0} k × At (λ x. ℕ) {a = 1} k",
        ),
        // an alias that drops its argument; the position that determines `A` holds a constructor
        (
            "(k : ℕ) → H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
            "k",
            "H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
        ),
        // (and with a variable there, which tells it)
        ("(k : ℕ) (ys : List ℕ) → H k ys", "k ys", "H k ys"),
        // a type by cases that computes at the use
        (
            "(k : ℕ) → H2 {n = zero} k tg × H2 {n = suc zero} k tg",
            "k",
            "H2 {n = 0} k tg × H2 {n = 1} k tg",
        ),
        // a projection
        (
            "(k : ℕ) → H3 {R = record { car = ℕ; pnt = zero }} k tr × H3 {R = record { car = ℕ; pnt = suc zero }} k tr",
            "k",
            "H3 {R = record {car = ℕ; pnt = 0}} k tr × H3 {R = record {car = ℕ; pnt = 1}} k tr",
        ),
        // a function by cases, stuck at the declaration
        (
            "(v : Vec zero) → H5 {n = zero} v tg × H5 {n = suc zero} v tg",
            "v",
            "H5 {n = 0} v tg × H5 {n = 1} v tg",
        ),
        // under a constant λ
        (
            "(k : ℕ) → H12 {a = zero} k tg × H12 {a = suc zero} k tg",
            "k",
            "H12 {a = 0} k tg × H12 {a = 1} k tg",
        ),
        (
            "(k : ℕ) → H13 {a = zero} {b = zero} k tg tg × H13 {a = zero} {b = suc zero} k tg tg",
            "k",
            "H13 {a = 0} {b = 0} k tg tg × H13 {a = 0} {b = 1} k tg tg",
        ),
        // a `mod _` block's parameter
        (
            "(k : ℕ) → item {n = zero} k tg × item {n = suc zero} k tg",
            "k",
            "item {n = 0} k tg × item {n = 1} k tg",
        ),
        // a path's end under a function by cases
        (
            "(p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) → H8 {a = zero} p tg × H8 {a = suc zero} p tg",
            "p",
            "H8 {a = 0} p tg × H8 {a = 1} p tg",
        ),
        // `y` determines `n`, and what comes before it waits
        (
            "(x : Vec (suc (suc zero))) (y : Vec (suc zero)) → H10 {n = suc zero} x (λ m. m) y",
            "x y",
            "H10 x (λ m. m) y",
        ),
        (
            "(k : ℕ) (ys : List (ℕ → ℕ)) → H7 {A = ℕ → ℕ} k (λ n. n) ys",
            "k ys",
            "H7 k (λ n. n) ys",
        ),
        // `xs` determines `A`; `z`, which a constructor does not tell, is written, and waits
        (
            "(xs : List (ℕ → ℕ)) → K2 {A = ℕ → ℕ} {z = λ n. n} xs pt2",
            "xs",
            "K2 {z = λ n. n} xs pt2",
        ),
        // (and where `z` is left out too, so is `A`)
        (
            "(xs : List ℕ) (z : ℕ) (p : Pt2 ℕ z) → K2 xs p",
            "xs z p",
            "K2 xs p",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty}\ng{k} {pats} = ?\n"));
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<String>>()
    });
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    assert_eq!(shown, want);
}

/// A refusal's two sides, and a goal beside a hypothesis, that differ in such an argument alone.
#[test]
fn two_terms_seen_side_by_side_never_read_alike() {
    let src = format!(
        "{PRE}
bad : (k : ℕ) → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
bad k u = u

holed : (k : ℕ) → Same k k → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
holed k s u = ?
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        let e = &d.errors[0];
        assert_eq!(e.kind, EK::TypeMismatch);
        let (zero, one) = ("At (λ x. ℕ) {a = 0} k", "At (λ x. ℕ) {a = 1} k");
        let said = e.message.finding();
        assert!(
            said.contains(&format!("`{zero}`")) && said.contains(&format!("`{one}`")),
            "{said}"
        );
        assert!(!said.contains("are identical"), "{said}");
        assert_eq!(
            (e.expected().as_deref(), e.actual().as_deref()),
            (Some(one), Some(zero))
        );
        // (a line that is not in question is printed by the rule all the same)
        let (context, ty) = goal(c, "holed");
        assert!(
            context.contains("s : Same k k") && context.contains(&format!("u : {zero}")),
            "{context}"
        );
        assert_eq!(ty, one);
    });
}

/// The positions are those of the head's whole telescope: inside the head's own `mod _` block, where the block's parameters are not
/// written; beside level arguments; and in an application that goes on past the telescope.
#[test]
fn the_positions_are_counted_alike_inside_a_block_beside_levels_and_past_the_telescope() {
    let src = format!(
        "{PRE}
mod _ (B : Type 0) where
  keep : {{A : Type 0}} → A → B → A
  keep a b = a

  inside : (a : ℕ) (b : B) → Same (keep a b) (keep zero b) → ℕ
  inside a b u = ?

outside : (a b : ℕ) → Same (keep ℕ a b) a → ℕ
outside a b u = ?

idl {{ℓ}} : {{A : Type ℓ}} → A → A
idl x = x

Wrapl {{ℓ}} : {{A : Type ℓ}} → A → Type 0
Wrapl x = ℕ

levels {{ℓ}} : (A : Type ℓ) (x : A) → Same (idl zero) zero → Wrapl (idl x) → ℕ
levels A x u v = ?

abbrev Arrow : Type 0
Arrow = ℕ → ℕ

on : {{A : Type 0}} → A → Arrow
on x = λ n. n

past : (a : ℕ) → Same (on a zero) (on zero a) → ℕ
past a u = ?
"
    );
    with(&src, |c| {
        let line = |name: &str, of: &str| {
            let (context, _) = goal(c, name);
            let line = context.lines().find(|l| l.trim().starts_with(of));
            line.unwrap_or_else(|| panic!("{name}: {context}"))
                .trim()
                .to_string()
        };
        assert_eq!(line("inside", "u :"), "u : Same (keep a b) (keep 0 b)");
        assert_eq!(line("outside", "u :"), "u : Same (keep ℕ a b) a");
        assert_eq!(
            line("levels", "u :"),
            // (`idl 0` has its type from its place, which `Same`'s `A` fixes)
            "u : Same {A = ℕ} (idl 0) 0"
        );
        assert_eq!(line("levels", "v :"), "v : Wrapl (idl x)");
        assert_eq!(line("past", "u :"), "u : Same (on a 0) (on {A = ℕ} 0 a)");
    });
}

/// A term that is shown because it did NOT pass its check has every implicit argument written. That `y`'s type fixes `n` is a fact
/// about well-typed terms: here `rw`'s motive is `λ x. G1 {n = x} y` with `y : Tg a`, and by the rule it would read `λ x. G1 y`, which
/// is a well-typed family.
#[test]
fn a_term_that_failed_its_check_is_printed_with_every_implicit_argument() {
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

G1 : {{n : ℕ}} (y : Tg n) → Type 0
G1 y = ℕ

r1 : (a b : ℕ) (e : a ≡ b) (y : Tg a) → G1 y
r1 a b e y = rw e ?
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "r1").expect("r1");
        assert_eq!(
            d.errors[0].kind,
            EK::RewriteMotiveIllTyped,
            "{:?}",
            d.errors
        );
        let said = d.errors[0].message.finding();
        assert!(said.ends_with(": `G1 {n = x} y`"), "{said}");
    });
}

/// A variable that the reader cannot write tells nothing: its name is the display's own. (By the rule without that clause, and before
/// the two variables had two names, the message read "as printed, the two types are identical: expected type `G1 x`,
/// but this has type `G1 x`". `search` takes no unnamed binder as a hypothesis,
/// so here a blank is solved by each.)
#[test]
fn a_variable_that_the_reader_cannot_write_tells_nothing() {
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

G1 : {{n : ℕ}} (y : Tg n) → Type 0
G1 y = ℕ

data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (x : Tg n) → W n x → P n

n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : G1 t = ? in let v : G1 s = u in zero
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "n2").expect("n2");
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        let said = e.message.finding();
        assert!(!said.contains("are identical"), "{said}");
        assert!(
            said.contains("expected type `G1 {n = 1} x'`, but this has type `G1 {n = 0} x`"),
            "{said}"
        );
    });
    // `rw` says so if the goal's TEXT shows what it looked for. (The two were printed apart, and the goal's own
    // binder took the name that the other text gave to an unnamed induction hypothesis: "Looked for `g1 h` in the goal
    // `(h : Tg (sz r)) → G2 0 (g1 h)`", under "The goal as printed shows that endpoint". A hypothesis is now shown as the call, so
    // here the binder with no name is a field that the pattern leaves as `_`.)
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

g1 : {{n : ℕ}} (y : Tg n) → ℕ
g1 y = zero

G2 : (k m : ℕ) → Type 0
G2 k m = ℕ

data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (hl : Tg n) → W n hl → P n

f9 : (m : ℕ) → P m → Tg m
f9 m (mk _ p) = let t : Tg m = _ in let a : W m t = p in let e : g1 t ≡ zero = ? in let u : (hl : Tg (suc m)) → G2 zero (g1 hl) = rw e ? in tg
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f9").expect("f9");
        let e =
            (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence)).expect("no occurrence");
        let said = e.message.finding();
        assert!(!said.contains("as printed shows"), "{said}");
        assert!(
            said.contains("`g1 {n = m} hl`")
                && said.contains("`(hl' : Tg (suc m)) → G2 0 (g1 hl')`"),
            "{said}"
        );
    });
}

/// In a GOAL's RECORD such a variable does tell, if the record lists it with its type: the line stands right
/// above, all the record's texts go by one assignment of names, and no two lines share a name. So a goal reads alike whether or not the
/// clause binds the signature's implicit arguments. (It read `p : ◌≡◌ {A = A} x y` ⊢ `◌≡◌ {A = A} y x`, and a path at a dimension
/// `q @ i ⟨x, y⟩`.) A message stays as it was: it has no lines above it.
#[test]
fn in_a_goals_record_a_variable_that_the_record_lists_tells_its_type() {
    let decls = "
infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
";
    let sym = "sym : {A : Type 0} {x y : A} → x ≡ y → y ≡ x";
    let at = "at : {A : Type 0} {x y : A} (q : x ≡ y) (i : 𝕀) → q i ≡ q i";
    let unbound = format!("{PRE}{decls}\n{sym}\nsym p = ?\n\n{at}\nat _ i = ?\n");
    let bound = format!(
        "{PRE}{decls}\n{sym}\nsym {{A = A}} {{x = x}} {{y = y}} p = ?\n\n{at}\nat {{A = A}} {{x = x}} {{y = y}} q i = ?\n"
    );
    let shown = |src: &str| with(src, |c| ["sym", "at"].map(|name| goal(c, name)));
    let [(sym_lines, sym_goal), (at_lines, at_goal)] = shown(&unbound);
    assert_eq!(sym_goal, "y ≡ x");
    assert!(sym_lines.contains("x : A  (not in scope)"), "{sym_lines}");
    assert!(sym_lines.contains("p : x ≡ y"), "{sym_lines}");
    assert_eq!(at_goal, "q i ≡ q i");
    assert!(at_lines.contains("q : x ≡ y  (not in scope)"), "{at_lines}");
    // with the names bound the same texts, less the notes
    let plain = |lines: &str| lines.replace("  (not in scope)", "");
    let [(sym_bound, sym_goal_bound), (at_bound, at_goal_bound)] = shown(&bound);
    assert_eq!((plain(&sym_lines), sym_goal), (sym_bound, sym_goal_bound));
    assert_eq!((plain(&at_lines), at_goal), (at_bound, at_goal_bound));
    // where a text of the record is cut short, the part that tells may be what was cut: nothing is listed then (as in
    // `a : Foo x`, `b : Foo y` under two lines that were cut before `n` and `m`)
    let big = "ℕ → ".repeat(2_500) + "ℕ";
    let cut = format!(
        "{PRE}\ndata Vc (A : Type 0) (n : ℕ) : Type 0 where\n  vc : Vc A n\n\nFoo : {{n : ℕ}} → Vc ({big}) n → Type 0\nFoo v = ℕ\n\n\
         t : {{n m : ℕ}} (x : Vc ({big}) n) (y : Vc ({big}) m) → Foo x → Foo y → ℕ\nt _ _ a b = ?\n"
    );
    let lines = with(&cut, |c| goal(c, "t").0);
    assert!(
        lines.contains("a : Foo {n = n} x") && lines.contains("b : Foo {n = m} y"),
        "{}",
        lines
            .lines()
            .filter(|l| l.len() < 200)
            .collect::<Vec<_>>()
            .join("\n")
    );
    // (The check can say no: with lines that `antt check` shows whole, the two lines do tell, and `n` and `m` are left out. A host that shows less of a text whole
    // cuts those lines before `n` and `m`, and then `a` and `b` read alike: `report::TextRoom` says so.)
    let middling = "ℕ → ".repeat(800) + "ℕ";
    assert!((crate::report::SHOWN_CAP..crate::report::WHOLE_IN_TEXT).contains(&middling.len()));
    let lines = with(&cut.replace(&big, &middling), |c| goal(c, "t").0);
    assert!(
        lines.contains("a : Foo x") && lines.contains("b : Foo y"),
        "{}",
        lines
            .lines()
            .filter(|l| l.len() < 200)
            .collect::<Vec<_>>()
            .join("\n")
    );
    // so where a line is cut only once it is filled in, when the declaration ends (as in `⊢ G a` under a cut line)
    let late = format!(
        "{PRE}\ndata Box (A : Type 0) (n : ℕ) : Type 0 where\n  box : Box A n\n\nG : {{n : ℕ}} {{A : Type 0}} → Box A n → Type 0\nG b = ℕ\n\n\
         apd : {{A : Type 0}} {{B : A → Type 0}} → ((a : A) → B a) → (a : A) → B a\napd f a = f a\n\n\
         bigv : (n : ℕ) → Box ({big}) n\nbigv n = box\n\nt2 : (n : ℕ) → G (bigv n)\nt2 n = apd {{B = λ w. G w}} (λ _. ?) (bigv n)\n"
    );
    let shown = with(&late, |c| goal(c, "t2").1);
    assert!(
        shown.starts_with("G {n = n} {A = ℕ → "),
        "{}",
        &shown[..shown.len().min(80)]
    );
    // a probe's verdict writes everything, as before
    let probe = format!("{PRE}{decls}\n{sym}\nsym p = {{! p !}}\n");
    with(&probe, |c| {
        let d = c.decls.iter().find(|d| d.name == "sym").expect("sym");
        let said = (d.goals[0].probe.as_ref()).and_then(|p| p.error.clone());
        let said = said.expect("it does not fit");
        assert!(
            said.contains("expected type `◌≡◌ {A = A} y x`, but this has type `◌≡◌ {A = A} x y`"),
            "{said}"
        );
    });
}

/// `{-` opens a block comment and `-}` closes one, `{!` and `!}` a probe, and a name may begin or end with `-` or `!`: a space keeps the
/// brace from it. Pasted back, `{-n = 0}` and `{!n = 0}` stopped the whole file, and `{-a = x-}` would have been read as nothing at all.
#[test]
fn a_brace_is_kept_from_a_name_that_begins_or_ends_with_a_dash() {
    let decls = "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

nm : { -n : ℕ} (y : Tg -n) → Type 0
nm y = ℕ

np : { !n : ℕ} (y : Tg !n) → Type 0
np y = ℕ
";
    let src = format!(
        "{PRE}{decls}
g0 : nm {{ -n = zero }} tg → ℕ
g0 u = ?

g1 : (x- : ℕ) → At (λ _. ℕ) {{a = x- }} x- → ℕ
g1 x- u = ?

g2 : (x! : ℕ) → np {{ !n = x! }} tg → ℕ
g2 x! u = ?
"
    );
    let shown = with(&src, |c| {
        ["g0", "g1", "g2"].map(|name| {
            let (context, _) = goal(c, name);
            let mut lines = context.lines().map(str::trim);
            let line = lines.find_map(|line| line.strip_prefix("u : "));
            line.expect("u's line").to_string()
        })
    });
    assert_eq!(
        shown,
        [
            "nm { -n = 0} tg",
            "At (λ x. ℕ) {a = x- } x-",
            "np { !n = x! } tg"
        ]
    );
    let again = format!(
        "{PRE}{decls}
abbrev back0 : Type 0
back0 = {}

abbrev back1 : (x- : ℕ) → Type 0
back1 x- = {}

abbrev back2 : (x! : ℕ) → Type 0
back2 x! = {}
",
        shown[0], shown[1], shown[2]
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The same for a record value's first and last field, and for a list of levels. Unspaced, `record {-f = x-; g- = x-}` reads back as one
/// comment, and `Up {-ℓ} ℕ` as one that nothing closes. (`Up`'s level is written: only its result names it.)
#[test]
fn a_brace_is_kept_from_a_label_or_a_level_that_begins_or_ends_with_a_dash() {
    let decls = "
record R- : Type 0 where
  -f : ℕ
  g- : ℕ

data TRm (r : R-) : Type 0 where
  trm : TRm r

data Up { -ℓ } (A : Type 0) : Type -ℓ where
  up : A → Up A
";
    let src = format!(
        "{PRE}{decls}
g0 : (x- : ℕ) → TRm (record {{ -f = x-; g- = x- }})
g0 x- = ?

g1 {{ -ℓ }} : ℕ → Up {{ -ℓ }} ℕ
g1 n = ?

g2 {{ ℓ- }} : ℕ → Up {{ ℓ- }} ℕ
g2 n = ?
"
    );
    let shown = with(&src, |c| {
        [goal(c, "g0").1, goal(c, "g1").1, goal(c, "g2").1]
    });
    assert_eq!(
        shown,
        [
            "TRm record { -f = x-; g- = x- }",
            "Up { -ℓ} ℕ",
            "Up {ℓ- } ℕ"
        ]
    );
    let again = format!(
        "{PRE}{decls}
abbrev back0 : (x- : ℕ) → Type 0
back0 x- = {}

abbrev back1 {{ -ℓ }} : Type -ℓ
back1 = {}

abbrev back2 {{ ℓ- }} : Type ℓ-
back2 = {}
",
        shown[0], shown[1], shown[2]
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The same for what antt TELLS THE USER TO WRITE: the edit that decides an implicit argument or a constructor's field which was left
/// undetermined (the report's `"edit"`, and "to decide it, write: …"), and the binding that a clause lacks. Each is taken as it is
/// printed, its slot filled, and put back: all is admitted. Unspaced, `len {-A = ℕ} []` stopped the whole file.
#[test]
fn a_brace_is_kept_from_such_a_name_in_what_antt_tells_the_user_to_write() {
    for (a, group) in [
        ("-A", "{ -A = ▢}"),
        ("!A", "{ !A = ▢}"),
        ("A-", "{A- = ▢}"),
        ("A", "{A = ▢}"),
    ] {
        let decls = format!(
            "
len : {{ {a} : Type 0 }} → List {a} → ℕ
len xs = zero

data Box : Type 1 where
  box : {{ {a} : Type 0 }} → List {a} → Box
"
        );
        let open = format!("{PRE}{decls}\nu : ℕ\nu = len []\n\nb : Box\nb = box []\n");
        let edits = with(&open, |c| {
            ["u", "b"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let all: Vec<String> = (d.obligations.iter())
                    .flat_map(|o| o.decided_by.iter().map(|e| e.edit.clone()))
                    .collect();
                assert_eq!(all.len(), 1, "{name}: {:?}", d.obligations);
                all[0].clone()
            })
        });
        assert_eq!(
            edits,
            [format!("len {group}"), format!("box {group}")],
            "{a}"
        );
        let [len, boxed] = edits.map(|e| e.replace('▢', "ℕ"));
        let again = format!("{PRE}{decls}\nu : ℕ\nu = {len} []\n\nb : Box\nb = {boxed} []\n");
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(
                    d.status,
                    Status::Admitted,
                    "{}: {:?} {:?}",
                    d.name,
                    d.errors,
                    d.obligations
                );
            }
        });
    }
    // a name that the signature binds and the clause does not: the binding ends with the name too
    for (a, group) in [
        ("-n", "{ -n = -n}"),
        ("n-", "{n- = n- }"),
        ("!n!", "{ !n! = !n! }"),
        ("n", "{n = n}"),
    ] {
        let src = format!(
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf x = {a}\n"
        );
        let said = with(&src, |c| {
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            d.errors[0].message.finding()
        });
        let wanted = format!("bind it on the left of the clause, `f {group} … = …`");
        assert!(said.contains(&wanted), "{a}: {said}");
        let again = format!(
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf {group} x = {a}\n"
        );
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        });
    }
}

/// And for the advice of two refusals: "give it as …", where something needs a type that an implicit argument has not determined yet, and
/// "write … at that …", where the only value for one would use a variable that is not in scope for it. The group is taken as it is
/// printed, its `…` filled, and written after the head: all is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_the_advice_of_a_refusal() {
    let admitted = |src: String| {
        with(&src, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        })
    };
    let first_error = |src: &str, name: &'static str| {
        with(src, move |c| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.errors[0].words().into_owned()
        })
    };
    for (a, group) in [("-A", "{ -A = …}"), ("!A", "{ !A = …}"), ("A", "{A = …}")] {
        let app =
            format!("abbrev app : {{ {a} B : Type 0 }} → ({a} → B) → {a} → B\napp f x = f x\n");
        let body = "(λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ])";
        let said = first_error(
            &format!("{PRE}\n{app}\nabbrev w : ℕ\nw = app {body} _\n"),
            "w",
        );
        assert!(
            said.contains(&format!("; give it as `app {group}`")),
            "{a}: {said}"
        );
        let given = group.replace('…', "ℕ");
        admitted(format!(
            "{PRE}\n{app}\nabbrev w : ℕ\nw = app {given} {body} zero\n"
        ));
    }
    for (n, group) in [("-n", "{ -n = …}"), ("!n", "{ !n = …}"), ("n", "{n = …}")] {
        let decls = format!(
            "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

k : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → ℕ
k f = zero

each : (x : ℕ) → Tg x
each x = tg

data Fam : Type 0 where
  fam : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → Fam
"
        );
        let said = first_error(&format!("{PRE}{decls}\nu : ℕ\nu = k (λ x. each x)\n"), "u");
        assert!(
            said.contains(&format!("write `{group}` at that `k`")),
            "{n}: {said}"
        );
        let given = group.replace('…', "zero");
        admitted(format!("{PRE}{decls}\nu : ℕ\nu = k {given} (λ x. tg)\n"));
        // (the same of a constructor's implicit field)
        let said = first_error(
            &format!("{PRE}{decls}\nv : Fam\nv = fam (λ x. each x)\n"),
            "v",
        );
        assert!(
            said.contains(&format!("write `{group}` at that `fam`")),
            "{n}: {said}"
        );
        admitted(format!(
            "{PRE}{decls}\nv : Fam\nv = fam {given} (λ x. tg)\n"
        ));
    }
}

/// One more piece of advice: how an implicit argument is given that only the result type determines. Written as it is printed, it is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_more_pieces_of_advice() {
    let admitted = |src: String| {
        with(&src, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(
                    d.status,
                    Status::Admitted,
                    "{}: {:?} {:?}",
                    d.name,
                    d.errors,
                    d.obligations
                );
            }
        })
    };
    // the note on an implicit argument that only the result type determines
    for (a, group) in [("-a", "{ -a = …}"), ("a", "{a = …}")] {
        let decls = format!(
            "
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev rfl : {{ {a} : ℕ }} → Path ℕ {a} {a}
rfl = λ {{ {a} }} i. {a}

abbrev const : {{A B : Type 0}} → A → B → A
const a b = a
"
        );
        let notes = with(
            &format!("{PRE}{decls}\nabbrev l : ℕ\nl = const zero rfl\n"),
            |c| {
                let d = c.decls.iter().find(|d| d.name == "l").expect("l");
                let notes: Vec<String> = d
                    .obligations
                    .iter()
                    .filter_map(|o| o.note.clone())
                    .collect();
                notes.join("\n")
            },
        );
        assert!(
            notes.contains(&format!("give it as `{group}`")),
            "{a}: {notes}"
        );
        let given = group.replace('…', "zero");
        admitted(format!(
            "{PRE}{decls}\nabbrev l : ℕ\nl = const zero (rfl {given})\n"
        ));
    }
}

/// Nor that of a constructor that the file's header brings, also where the declaration itself binds the same spelling somewhere, `let nay … in …`: from
/// that binder inward the word means the variable, and in a pattern of another clause it is read as the constructor (it
/// was once a fault). The proposal is added with its `?` filled, and all is admitted. (How the question is recorded and replayed:
/// `incr::probe_tests::as_a_pattern_reads_it_the_header_brings_what_the_group_binds_too`. A refused group has no record.)
#[test]
fn a_proposed_pattern_names_no_variable_like_a_constructor_that_the_declaration_binds_anew() {
    use crate::session::{Cache, CheckOptions, MemoryModules, check_with};
    for (con, word, leaf) in BROUGHT_AND_BOUND_ANEW {
        let low = format!(
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n"
        );
        let dir = std::env::temp_dir().join(format!("antt-bound-anew-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = |clauses: &str| {
            let text = format!("from lib.Low use Tw, {leaf}, yea, W, mk\n\nf : W → Tw\n{clauses}");
            let (low, dir) = (low.clone(), dir.clone());
            antt_terms::with_large_stack(move |stack| {
                let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
                let options = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    ..CheckOptions::on(stack)
                };
                let c = check_with(&text, "lib.App", &mut files, options);
                assert!(c.stopped.is_none(), "{:?}", c.stopped);
                let f = c.decls.iter().find(|d| d.name == "f").expect("f");
                f.errors.first().map(|e| e.words().into_owned())
            })
        };
        for (written, constructor) in [
            // (the control: nothing in the declaration binds the spelling)
            ("f (mk _ yea) = yea\n".to_string(), word.to_string()),
            (
                format!("f (mk _ yea) = let {word} : Tw = yea in {word}\n"),
                format!("lib.Low.{con}"),
            ),
        ] {
            let said = run(&written).expect("a clause is missing");
            let proposed = (super::told_to_write_whole(&said).into_iter())
                .find(|line| line.starts_with("f (mk "))
                .unwrap_or_else(|| panic!("{leaf}: {said}"));
            // (where the constructor comes in under an `as` name, its print is not checked here: pasting it back is)
            assert!(
                con != word || proposed == format!("f (mk _ {constructor}) = …"),
                "{leaf}: {said}"
            );
            let filled = proposed.replace('…', "yea");
            assert_eq!(run(&format!("{written}{filled}\n")), None, "{filled}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Each row: a constructor, the name of `mk`'s field (the word that the header brings the constructor under), and the header's leaf. `Prim` is the
/// only word under which a line can bring an item while it is also a qualifier's first segment.
const BROUGHT_AND_BOUND_ANEW: [(&str, &str, &str); 3] = [
    ("nay", "nay", "nay"),
    ("Prim", "Prim", "Prim"),
    ("nay", "Prim", "nay as Prim"),
];

/// So too for the binder of an `elim`'s case in a printed term, whose name antt picks: under the same header, and with the spelling bound somewhere
/// else in the declaration, a goal showed `mk nay b ↦ b`, and pasted that is refused, "no case for 1 constructor". The
/// goal is pasted in the type's place, and gives itself.
#[test]
fn a_printed_cases_binder_is_not_named_like_a_constructor_that_the_declaration_binds_anew() {
    use crate::session::{CheckOptions, MemoryModules, check_with};
    let goal = |(con, word, leaf): (&str, &str, &str), ty: &str, body: &str| {
        let low = format!(
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n\n\
             pub data Q : Tw → Type 0 where\n  q : (t : Tw) → Q t\n"
        );
        let text = format!(
            "from lib.Low use Tw, {leaf}, yea, W, mk, Q\n\nt : (w : W) → {ty}\nt w = {body}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            let c = check_with(&text, "lib.App", &mut files, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.errors.len(), 0, "{text}: {:?}", t.errors);
            t.goals[0].goal_text()
        })
    };
    let written = "Q (elim w [ mk _ b ↦ b ])";
    let binding = |word: &str| format!("let u : Tw = (let {word} : Tw = yea in {word}) in ?h");
    for row in BROUGHT_AND_BOUND_ANEW {
        let primed = format!("Q (elim w as (λ x. Tw) [ mk {}' b ↦ b ])", row.1);
        for body in ["?h", &binding(row.1)] {
            assert_eq!(goal(row, written, body), primed, "{}: {body}", row.2);
            assert_eq!(goal(row, &primed, body), primed, "{}: {body}", row.2);
        }
    }
    // (The control: no line brings an item under `Prim`, so the word is the prelude's qualifier alone. A pattern binds it like any other.)
    let (row, kept) = (
        ("nay", "Prim", "nay"),
        "Q (elim w as (λ x. Tw) [ mk Prim b ↦ b ])",
    );
    assert_eq!(goal(row, written, &binding("Prim")), kept);
    assert_eq!(goal(row, kept, &binding("Prim")), kept);
}

/// A proposed clause or case gives no variable a name that a pattern there would not bind: that of a constructor of the module's own or of the
/// prelude's, of the `where`-bound function whose clause it is, or of a level parameter. Such a variable is written `_`. A field's name that nothing else is
/// spelled like is kept. One that repeats is told apart by primes, in a clause and in a case alike, and the primed name is held to the same.
/// Each proposal is looked for in what is printed; then it is added with its `?` filled, and all is admitted.
#[test]
fn a_proposed_pattern_names_no_variable_like_a_constructor() {
    let decls = "
data Tw : Type 0 where
  aa bb : Tw

data Dc (A : Type 0) : Type 0 where
  yea : A → Dc A
  nay : A → Dc A

data Wr : Type 0 where
  own : (nay : Tw) → Dc Tw → Wr
  pre : (refl : Tw) → Dc Tw → Wr
  free : (kept : Tw) → Dc Tw → Wr

data Pr : Type 0 where
  x' : Pr
  two : (x : Tw) → (x : Tw) → Pr

data Hp : Type 0 where
  hp : (help : Tw) → Dc Tw → Hp

data Dd : Type 0 where
  dd : (x : Tw) → Dd
  ee : Dd

data Ww : Type 0 where
  ww : Dd → Dd → Ww

data Ix : Tw → Type 0 where
  ia : (nay : Tw) → (kept : Tw) → Ix aa
  ib : Ix bb

data Lv : Type 0 where
  lv : (ℓ : Tw) → Dc Tw → Lv
";
    // (a function's text before its last clauses, and after them)
    let texts: [(&str, &str, &str, &[&str]); 10] = [
        (
            "cov",
            "cov : Wr → Tw\ncov (own _ (yea x)) = x\ncov (pre _ (yea x)) = x\ncov (free _ (yea x)) = x\n",
            "",
            &[
                "cov (own _ (nay _)) = …",
                "cov (pre _ (nay _)) = …",
                "cov (free kept (nay _)) = …",
            ],
        ),
        (
            "cases",
            "cases : Wr → Tw\ncases w = elim w [ own _ (yea x) ↦ x | pre _ d ↦ aa | free _ d ↦ aa",
            " ]\n",
            &["own _ (nay _)"],
        ),
        (
            "caseless",
            "caseless : Wr → Tw\ncaseless w = elim w [ ",
            " ]\n",
            &["own _ _", "pre _ _", "free kept _"],
        ),
        // (two fields of one name: in a case, and in the cases of an `elim` that has none)
        (
            "twice",
            "twice : Ww → Tw\ntwice w = elim w [ ww (dd _) ee ↦ aa | ww ee _ ↦ aa",
            " ]\n",
            &["ww (dd _) (dd _)"],
        ),
        (
            "caseless-twice",
            "caseless-twice : Pr → Tw\ncaseless-twice p = elim p [ ",
            " ]\n",
            &["x'", "two _ _"],
        ),
        // (at an index that is no variable, the cases are those that the index equations leave possible)
        (
            "at-an-index",
            "at-an-index : Ix aa → Tw\nat-an-index i = elim i [ ",
            " ]\n",
            &["ia _ kept"],
        ),
        // (a field that is called like a level parameter of the function)
        (
            "leveled",
            "leveled {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled A (lv _ (yea x)) = x\n",
            "",
            &["leveled A (lv _ (nay _)) = …"],
        ),
        (
            "leveled-case",
            "leveled-case {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled-case A w = elim w [ lv _ (yea x) ↦ x",
            " ]\n",
            &["lv _ (nay _)"],
        ),
        (
            "primed",
            "primed : Pr → Tw\nprimed x' = aa\n",
            "",
            &["primed (two _ _) = …"],
        ),
        (
            "outer",
            "outer : Hp → Tw\nouter h = help h\n  where\n    help : Hp → Tw\n    help (hp _ (yea x)) = x\n",
            "",
            &["help (hp _ (nay _)) = …"],
        ),
    ];
    let src = |filled: bool| {
        let each = texts.iter().map(|(name, before, after, proposed)| {
            let is_elim = before.contains("elim");
            let more: String = match (filled, is_elim) {
                (false, _) => String::new(),
                (true, false) => {
                    let indent = if *name == "outer" { "    " } else { "" };
                    (proposed
                        .iter()
                        .map(|p| format!("{indent}{}\n", p.replace('…', "aa"))))
                    .collect()
                }
                (true, true) => {
                    let cases: Vec<String> =
                        (proposed.iter().map(|p| format!("{p} ↦ aa"))).collect();
                    let bar = if before.trim_end().ends_with('[') {
                        ""
                    } else {
                        " | "
                    };
                    format!("{bar}{}", cases.join(" | "))
                }
            };
            format!("{before}{more}{after}\n")
        });
        format!("{PRE}{decls}\n{}", each.collect::<String>())
    };
    let said = with(&src(false), move |c| {
        texts.map(|(name, ..)| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.errors[0].words().into_owned()
        })
    });
    for ((name, _, _, proposed), said) in texts.iter().zip(&said) {
        for p in *proposed {
            assert!(said.contains(p), "{name}: {p}: {said}");
        }
    }
    with(&src(true), move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// And for the clauses that the clause compiler proposes: a missing clause that writes out an implicit argument, or a constructor's
/// implicit field. Each is taken as it is printed, its `?` filled, and added to the function: all is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_a_clause_that_antt_proposes() {
    for (n, zero_group, suc_group) in [
        ("-n", "{ -n = zero }", "{ -n = suc _}"),
        ("!n", "{ !n = zero }", "{ !n = suc _}"),
        ("n", "{n = zero}", "{n = suc _}"),
    ] {
        let decls = format!(
            "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Bx : Type 0 where
  mk : {{ {n} : ℕ }} → Tg {n} → Bx
"
        );
        let k = format!("k : {{ {n} : ℕ }} → Tg {n} → ℕ\nk {zero_group} t = zero\n");
        let h = format!("h : Bx → ℕ\nh (mk {zero_group} t) = zero\n");
        let src = format!("{PRE}{decls}\n{k}\n{h}");
        let missing = with(&src, |c| {
            ["k", "h"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let said = d.errors[0].words();
                let [clause] = &super::told_to_write_whole(&said)[..] else {
                    panic!("{name}: {said}")
                };
                clause.clone()
            })
        });
        assert_eq!(
            missing,
            [
                format!("k {suc_group} t = …"),
                format!("h (mk {suc_group} t) = …")
            ],
            "{n}"
        );
        let [more_k, more_h] = missing.map(|clause| clause.replace('…', "zero"));
        let again = format!("{PRE}{decls}\n{k}{more_k}\n\n{h}{more_h}\n");
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        });
    }
    // the pattern of an `elim`'s case, as a refusal states it
    for (n, m, pattern) in [("-n", "m-", "mk { -n = m- } t"), ("n", "m", "mk {n = m} t")] {
        let src = format!(
            "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Bx : Type 0 where
  mk : {{ {n} : ℕ }} → Tg {n} → Bx

same : Bx → Bx
same b = elim b [ mk {{ {n} = {m} }} t ↦ b ]
"
        );
        let said = with(&src, |c| {
            let d = c.decls.iter().find(|d| d.name == "same").expect("same");
            d.errors[0].message.finding()
        });
        assert!(said.contains(pattern), "{n}: {said}");
    }
}

/// The heads of these tests are sealed constants, whose declared type stands under the seal; `Both`'s `B` is left out only if the
/// types of the positions before the one that determines it are found there.
#[test]
fn a_definition_that_is_not_marked_abbrev_is_a_sealed_constant() {
    with(PRE, |c| {
        let (_, row) = (c.table.rows().find(|(_, g)| g.name == "Both")).expect("Both");
        assert!(
            matches!(row.kernel, crate::elab::KernelRef::Sealed(_)),
            "{:?}",
            row.kernel
        );
    });
}

/// The core text format writes an implicit argument like any other: what `antt-text`'s own parser reads has not moved.
#[test]
fn the_core_format_prints_an_implicit_argument_like_any_other() {
    let src = format!("{PRE}\nabbrev t : (x : ℕ) → Same x x → ℕ\nt x s = x\n");
    with(&src, |c| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        assert_eq!(
            c.type_of("t", stack).expect("admitted"),
            "(x : ℕ) → Same x x → ℕ"
        );
        let d = c.lookup_written("t").expect("t");
        let ty = c.globals.def(d).expect("t").ty;
        let plain = antt_text::print::Printer::of(&c.globals, stack).term(&[], ty);
        assert_eq!(
            plain,
            "(x : scratch.T.ℕ) → scratch.T.Same scratch.T.ℕ x x → scratch.T.ℕ"
        );
    });
}

/// `antt type` writes a field's implicit arguments in braces also where the record's value is a definition's call: which record that is of is
/// told by the definition's declared type. So too where it is a binder whose type is a shorthand for the record's. Guards against printing `(idF 𝒞).map X Y f`, which is read with `X` at the first
/// explicit place. Each printed type is then read again, and is the type that was printed.
#[test]
fn antt_type_writes_the_implicit_arguments_of_a_field_of_a_call_in_braces() {
    let decls = "
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0

record Fun (𝒞 : Cat) : Type 0 where
  map : {X Y : 𝒞.Ob} → 𝒞.Hom X Y → 𝒞.Hom X Y

idF : (𝒞 : Cat) → Fun 𝒞
idF 𝒞 = record { map = λ f. f }

abbrev t : (𝒞 : Cat) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same ((idF 𝒞).map f) f → ℕ
t 𝒞 X Y f s = zero

abbrev Short : Cat → Type 0
Short 𝒞 = Fun 𝒞

abbrev u : (𝒞 : Cat) (F : Short 𝒞) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same (F.map f) f → ℕ
u 𝒞 F X Y f s = zero
";
    // (`u`: a binder whose type is a shorthand for the record's, which the shorthand's body tells)
    let [shown, short] = with(&format!("{PRE}{decls}"), |c| {
        ["t", "u"].map(|name| (c.type_of(name, antt_terms::StackBudget::UNLIMITED)).expect(name))
    });
    assert!(!shown.contains(".map X Y f"), "{shown}");
    assert!(!short.contains(".map X Y f"), "{short}");
    let backs = format!("back : {shown}\nback = t\n\nback' : {short}\nback' = u\n");
    with(&format!("{PRE}{decls}\n{backs}"), |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Two names that are the display's own though they do not look it, and a message that compares two TEXTS. A λ does not
/// show its variable's type: `rw` looks for `λ x. S x x` in `K (λ x. S x x)`, at two types. And a binder of the goal takes the
/// spelling of an own item that the endpoint shows. A variable that is spelled like the library keeps its name, and so is told from an
/// item `lib'` that the other text shows.
#[test]
fn a_lambdas_variable_and_a_primed_variable_tell_nothing() {
    let decls = "
infix 4 ◌≡◌
abbrev pub ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

pub data 𝔹 : Type 0 where
  tt ff : 𝔹

pub data Tg (n : ℕ) : Type 0 where
  tg : Tg n

pub g1 : {n : ℕ} (y : Tg n) → ℕ
g1 y = zero

pub G2 : (k m : ℕ) → Type 0
G2 k m = ℕ

pub S : {A : Type 0} (x y : A) → ℕ
S x y = zero

pub K : (𝔹 → ℕ) → Type 0
K f = ℕ

pub lib' : Tg zero
lib' = tg

pub h1 : (y : Tg zero) → ℕ
h1 y = zero

pub f2 : (g : Tg zero → ℕ) {m : ℕ} (x : Tg m) → ℕ
f2 g x = zero

pub f3 : (g : Tg zero → ℕ) (x : Tg zero) → ℕ
f3 g x = zero
";
    let low = format!("pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n{decls}");
    let app = "from lib.Low use ℕ, zero, suc, 𝔹, Tg, ◌≡◌, g1, G2, S, K, lib', h1, f2, f3

l1 : ℕ
l1 = let e : ◌≡◌ {A = ℕ → ℕ} (λ x. S x x) (λ x. zero) = ? in let u : K (λ x. S x x) = rw e ? in zero

a1 : (lib : Tg (suc zero)) → ℕ
a1 lib = let e : g1 lib' ≡ zero = ? in let u : G2 zero (g1 lib) = rw e ? in zero

hh : ℕ
hh = zero

i2 : ℕ
i2 = let e : S hh hh ≡ zero = ? in let u : (hh : Tg zero) → G2 zero (S hh hh) = rw e ? in zero

e5 : (x : Tg zero) → ℕ
e5 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f2 h1 x) = rw e ? in zero

e6 : (x : Tg zero) → ℕ
e6 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f3 h1 x) = rw e ? in zero
";
    let said = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        ["l1", "a1", "i2", "e5", "e6"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let e = (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence))
                .unwrap_or_else(|| panic!("{name}: {:?}", d.errors));
            e.message.finding()
        })
    });
    for said in &said {
        assert!(!said.contains("as printed shows"), "{said}");
    }
    assert!(
        said[0].contains("`λ x. S {A = ℕ} x x`") && said[0].contains("`K (λ x. S {A = 𝔹} x x)`"),
        "{}",
        said[0]
    );
    assert!(
        said[1].contains("`g1 lib'`") && said[1].contains("`G2 0 (g1 lib)`"),
        "{}",
        said[1]
    );
    // (`rw` prints the two by one assignment of names, so the goal's own binder keeps off the item that the endpoint shows. Printed
    // apart they read `S hh hh` and `(hh : Tg 0) → G2 0 (S hh hh)`)
    assert!(
        said[2].contains("`S hh hh`") && said[2].contains("`(hh' : Tg 0) → G2 0 (S hh' hh')`"),
        "{}",
        said[2]
    );
    // (two arguments side by side read like an application, the more so where an implicit argument between them is left out: the
    // sentence asks for a PART of the goal, `antt_syntax::shows`. The second was so before this decision)
    assert!(
        said[3].contains("`h1 x` in the goal `G2 0 (f2 h1 x)`"),
        "{}",
        said[3]
    );
    assert!(
        said[4].contains("`h1 x` in the goal `G2 0 (f3 h1 x)`"),
        "{}",
        said[4]
    );
}

/// Nothing is left out of a text that is cut at its cap, since the cut may have taken away the argument that tells. Then nothing is
/// left out of the text that it is held against either, nor of the two normal forms. (With the found side alone
/// written in full the refusal read "first differ where one has `(pd (pd …` (expected), right after `Big2`, and the other has
/// `{A = Tg 0} (pd …`", of an argument that the two types share; and said the same again "computed as far as they go".)
#[test]
fn where_one_side_of_a_refusal_is_cut_both_write_every_implicit_argument() {
    let low = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Tg (n : ℕ) : Type 0 where
  tg : Tg n

pub pd : ℕ → ℕ
pd n = n

pub Big2 : {A : Type 0} (pad : ℕ) (x : A) (pad2 : ℕ) → Type 0
Big2 pad x pad2 = ℕ
"
    .to_string();
    let pad = |n: usize| format!("({}zero{})", "pd (".repeat(n), ")".repeat(n));
    // (five bytes to a `pd`: the expected type's text fits the cap of some 4,000 bytes, and the found type's does not)
    let app = format!(
        "from lib.Low use ℕ, zero, Tg, pd, Big2

e : (t0 : Tg zero) → ℕ
e t0 = let a : Big2 {} t0 {} = ? in let c : Big2 {} t0 {} = a in zero
",
        pad(240),
        pad(620),
        pad(240),
        pad(500)
    );
    let said = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let d = c.decls.iter().find(|d| d.name == "e").expect("e");
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        e.message.finding()
    });
    let head: String = said.chars().take(400).collect();
    assert!(said.contains(antt_text::print::CUT_MARKER), "{head}");
    assert!(
        said.contains("expected type `Big2 {A = Tg 0} (pd "),
        "{head}"
    );
    assert!(
        said.contains("this has type `Big2 {A = Tg 0} (pd "),
        "{head}"
    );
    assert!(!said.contains("has `{A = Tg 0}"), "{head}");
    assert!(!said.contains("computed as far as they go"), "{head}");
}

/// How a head's level arguments are printed: left out where the arguments of the application determine each of
/// them. Each printed type is then read again, and is the type that was printed: what is of the one is of the other.
#[test]
fn level_arguments_are_left_out_where_the_arguments_determine_them() {
    let decls = "
Eq {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Eq {A = A} x y = A

Fam {ℓ κ} : (A : Type ℓ) → (A → Type κ) → Type (ℓ ⊔ κ)
Fam A P = (a : A) → P a

data Boxed {ℓ} (A : Type ℓ) : Type ℓ where
  boxed : A → Boxed A

record ULift {ℓ κ} (A : Type ℓ) : Type (ℓ ⊔ κ) where
  lower : A

Of {ℓ} : {A : Type ℓ} → Boxed A → Type ℓ
Of {A = A} b = A

Down {ℓ κ} : {A : Type ℓ} → ULift {ℓ, κ} A → Type ℓ
Down {A = A} u = A

Two {ℓ κ} : Type (ℓ ⊔ κ) → Type (ℓ ⊔ κ)
Two A = A

Takes : (Type 0 → Type 0) → Type 0
Takes F = ℕ

data Good {ℓ} (F : Type ℓ → Type ℓ) : Type 0 where
  good : Good F

Has {ℓ} : {A : Type ℓ} → A → Type 0
Has x = ℕ
";
    let cases = [
        // the argument is a type, or a family of types, and a type is at one level
        ("{ℓ}", "(A : Type ℓ) (x : A) → Eq x x", "A x", "Eq x x"),
        ("{ℓ}", "(A : Type ℓ) → Boxed A", "A", "Boxed A"),
        ("", "Fam ℕ (λ n. List ℕ)", "", "Fam ℕ (λ n. List ℕ)"),
        ("", "Eq {A = ℕ} zero zero", "", "Eq {A = ℕ} 0 0"),
        // the level stands in the type of an argument whose text fixes its type
        ("{ℓ}", "(A : Type ℓ) (b : Boxed A) → Of b", "A b", "Of b"),
        (
            "{ℓ κ}",
            "(A : Type ℓ) (u : ULift {ℓ, κ} A) → Down u",
            "A u",
            "Down u",
        ),
        // a record value has its type from where it stands: it is of `ULift {0, κ} ℕ` for every `κ`
        (
            "{κ}",
            "Down {0, κ} {A = ℕ} (record { lower = zero })",
            "",
            "Down {0, κ} {A = ℕ} record {lower = 0}",
        ),
        // only the result names `κ`
        ("{κ}", "ULift {0, κ} ℕ", "", "ULift {0, κ} ℕ"),
        // neither level stands bare
        (
            "{ℓ κ}",
            "(A : Type (ℓ ⊔ κ)) → Two {ℓ, κ} A",
            "A",
            "Two {ℓ, κ} A",
        ),
        // a head that is applied to nothing
        ("", "Takes (Boxed {0})", "", "Takes (Boxed {0})"),
        // a family whose text fixes its type
        ("{ℓ}", "(F : Type ℓ → Type ℓ) → Good F", "F", "Good F"),
        // a λ's binder has its type from where the λ stands: `λ X. X` is of `Type ℓ → Type ℓ` for every `ℓ`
        ("", "Good {1} (λ X. X)", "", "Good {1} (λ X. X)"),
        // so the λ tells `Good` no level. With that level written the text fixes the binder's type, and the binder tells in its turn
        ("", "Good {1} (λ X. Boxed X)", "", "Good {1} (λ X. Boxed X)"),
        (
            "",
            "Good {1} (λ X. (z : X) → Has z)",
            "",
            "Good {1} (λ X. (z : X) → Has z)",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = match ty.rsplit_once(" → ") {
            Some((telescope, result)) => (format!("{telescope} → "), result),
            None => (String::new(), *ty),
        };
        again += &format!(
            "\nback{k} {levels} : {telescope}{result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A level is told also through a definition that unfolds everywhere, where it stands bare at a rigid place of the body:
/// `s : Set α`, with `Set α = α → hProp` and `hProp = (P : Type ℓ) × …`. Not through one that drops the level, one that is abstract,
/// or one in whose body the level stands under a function by cases. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_level_is_told_through_a_definition_that_unfolds_everywhere() {
    let decls = "
abbrev hProp {ℓ} : Type (ℓ + 1)
hProp = (P : Type ℓ) × (P → P)

abbrev Set {κ ℓ} : Type κ → Type (κ ⊔ (ℓ + 1))
Set α = α → hProp {ℓ}

infix 50 ◌∈◌
abbrev ◌∈◌ {κ ℓ} : {α : Type κ} → α → Set {κ, ℓ} α → Type ℓ
a ∈ s = (s a).0

abbrev Keep {κ ℓ} : Type (κ + 1)
Keep = Type κ

InKeep {κ ℓ} : Keep {κ, ℓ} → Type 0
InKeep x = ℕ

InOne {κ} : Keep {κ, κ} → Type 0
InOne x = ℕ

Crossed {κ ℓ} : Keep {κ, ℓ} → Keep {ℓ, κ} → Type 0
Crossed x y = ℕ

abbrev Joined {κ ℓ} : Type ((κ ⊔ ℓ) + 1)
Joined = hProp {κ ⊔ ℓ}

InJoined {κ ℓ} : Joined {κ, ℓ} → Type 0
InJoined x = ℕ

abbrev Drops {ℓ} : Type 0 → Type 0
Drops A = A

InDrops {ℓ} : Drops {ℓ} ℕ → Type 0
InDrops x = ℕ

Shut {ℓ} : Type (ℓ + 1)
Shut = Type ℓ

InShut {ℓ} : Shut {ℓ} → Type 0
InShut x = ℕ

abbrev Pick {ℓ} : ℕ → Type (ℓ + 1)
Pick zero = Type ℓ
Pick (suc n) = Type ℓ

abbrev ByCases {ℓ} : ℕ → Type (ℓ + 1)
ByCases n = Pick {ℓ} n

InByCases {ℓ} : (n : ℕ) → ByCases {ℓ} n → Type 0
InByCases n x = ℕ
";
    let cases = [
        (
            "{κ ℓ}",
            "(α : Type κ) (a : α) (s : Set {κ, ℓ} α) → ◌∈◌ {κ, ℓ} a s",
            "α a s",
            "a ∈ s",
        ),
        // of two levels the shorthand keeps the first: that one is told, and the group stays for the other's sake
        (
            "{κ ℓ}",
            "(x : Keep {κ, ℓ}) → InKeep {κ, ℓ} x",
            "x",
            "InKeep {κ, ℓ} x",
        ),
        ("{κ}", "(x : Keep {κ, κ}) → InOne {κ} x", "x", "InOne x"),
        // two positions, each of which tells one of the two
        (
            "{κ ℓ}",
            "(x : Keep {κ, ℓ}) (y : Keep {ℓ, κ}) → Crossed {κ, ℓ} x y",
            "x y",
            "Crossed x y",
        ),
        // a link of the chain at which the level does not stand bare
        (
            "{κ ℓ}",
            "(x : Joined {κ, ℓ}) → InJoined {κ, ℓ} x",
            "x",
            "InJoined {κ, ℓ} x",
        ),
        // the shorthand itself: only its result names `ℓ`
        ("{κ ℓ}", "(α : Type κ) → Set {κ, ℓ} α", "α", "Set {κ, ℓ} α"),
        (
            "{ℓ}",
            "(x : Drops {ℓ} ℕ) → InDrops {ℓ} x",
            "x",
            "InDrops {ℓ} x",
        ),
        ("{ℓ}", "(x : Shut {ℓ}) → InShut {ℓ} x", "x", "InShut {ℓ} x"),
        (
            "{ℓ}",
            "(n : ℕ) (x : ByCases {ℓ} n) → InByCases {ℓ} n x",
            "n x",
            "InByCases {ℓ} n x",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            // (without what the goal computes to)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|shown| {
                shown
                    .split("  (computed")
                    .next()
                    .expect("a first part")
                    .to_string()
            })
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {levels} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// No level is told from under a face. Where the face never holds,
/// `ℕ → [ 0 = 1 ] → Type ℓ` is one type for every `ℓ`. The level is written under a face that can hold too: that is the rule's price.
#[test]
fn no_level_is_told_from_under_a_face() {
    let decls = "
f {ℓ} : (φ : 𝔽) → (ℕ → [ φ ] → Type ℓ) → Type (ℓ + 1)
f φ u = Type ℓ
";
    let cases = [
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {0} (0 = 1) x"),
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {1} (0 = 1) x"),
        ("(φ : 𝔽) (x : ℕ → [ φ ] → Type 0)", "φ x", "f {0} φ x"),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (telescope, binders, ty)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {telescope} → {ty}\ng{k} {binders} = ?\n");
    }
    with(&src, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for (k, (.., ty)) in cases.iter().enumerate() {
            let goal = goal(c, &format!("g{k}")).1;
            let stated = goal.split("  (computed").next().expect("a first part");
            assert_eq!(stated, *ty);
        }
    });
}

/// How a path applied to a dimension is printed: as one writes it, `p i`. Each printed type is then read
/// again, and is the type that was printed.
#[test]
fn a_path_applied_to_a_dimension_is_printed_as_one_writes_it() {
    let decls = "
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data On (n : ℕ) : Type 0 where
  on : On n

const : (a : ℕ) → Line a a
const a = λ i. a

abbrev Between : {a b : ℕ} → Line a b → Line a b → Type 0
Between {a = a} {b = b} p q = (i : 𝕀) → Line a b [ i = 0 ↦ p | i = 1 ↦ q ]

Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over a b F = ℕ
";
    let cases = [
        // a variable of the context, a binder that the text shows with its type, a definition applied
        (
            "(a b : ℕ) (p : Line a b) (i : 𝕀) → On (p i)",
            "a b p i",
            "On (p i)",
            true,
        ),
        (
            "(a b : ℕ) (i : 𝕀) → (p : Line a b) → On (p i)",
            "a b i",
            "(p : Line a b) → On (p i)",
            true,
        ),
        (
            "(a : ℕ) (i : 𝕀) → On (const a i)",
            "a i",
            "On (const a i)",
            true,
        ),
        // a path between paths, applied twice
        (
            "(a : ℕ) (s : Between (const a) (const a)) (i j : 𝕀) → On (s i j)",
            "a s i j",
            "On (s i j)",
            true,
        ),
        // a λ's variable
        (
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (p i))",
            "a b i",
            "Over a b (λ p. On (p i))",
            true,
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, ..)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected, read), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        if *read {
            // (the first arrow ends the telescope that the clause binds)
            let (telescope, result) = ty.split_once(" → ").expect("a telescope");
            again += &format!(
                "\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
            );
        }
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Where a λ's binder counts as typed: where the λ stands in a place whose type the text fixes. The sign is `keep`'s
/// implicit argument: `keep (p i)` where the binder of `p` counts as typed, so that `p i` tells it, and `keep {A = ℕ} (p i)` where not. Each
/// printed type is then read again, and is the type that was printed. The rule holds in a goal's record alone: a refusal's two sides are
/// printed without it. (So is a term that `rw` looked for beside its goal: [`a_lambdas_variable_and_a_primed_variable_tell_nothing`].)
#[test]
fn a_lambda_that_stands_where_the_text_fixes_its_type_types_its_binder() {
    let decls = "
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Lines : ℕ → Type 0
Lines a = (i : 𝕀) → Line a a [ ]

data On (n : ℕ) : Type 0 where
  on : On n

data Ways (a b : ℕ) : Type 0 where
  w0 : Ways a b
  w1 : Line a b → Ways a b
  w2 : (ℕ → Line a b) → Ways a b → Ways a b

data Ring : Type 0 where
  pt : Ring
  around : (i : 𝕀) → Ring [ i = 0 ↦ pt | i = 1 ↦ pt ]

data Steps : ℕ → Type 0 where
  stop : Steps zero
  step : (n : ℕ) → Line n n → Steps n → Steps (suc n)

Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over a b F = ℕ

Two : (a b : ℕ) → (Line a b → Line b a → Type 0) → Type 0
Two a b F = ℕ

Pairs : (a b : ℕ) → ((Line a b → Type 0) × (Line b a → Type 0)) → Type 0
Pairs a b F = ℕ

Any : {A : Type 0} → (A → Type 0) → A → Type 0
Any F x = ℕ

AnyFirst : {A : Type 0} → A → (A → Type 0) → Type 0
AnyFirst x F = ℕ

Dim : (a b : ℕ) → (𝕀 → Line a b → Type 0) → Type 0
Dim a b F = ℕ

record Fam (a b : ℕ) : Type 1 where
  fam : Line a b → Type 0

Fams : (a b : ℕ) → Fam a b → Type 0
Fams a b F = ℕ

keep : {A : Type 0} → A → A
keep x = x
";
    let cases = [
        // an explicit argument of a head whose text fixes its type; two binders
        (
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (keep (p i)))",
            "a b i",
            "Over a b (λ p. On (keep (p i)))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → Two a b (λ p q. Same (p i) (q i))",
            "a b i",
            "Two a b (λ p q. Same (p i) (q i))",
        ),
        // a component of a tuple in such a place
        (
            "(a b : ℕ) (i : 𝕀) → Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
            "a b i",
            "Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
        ),
        // under a dimension's λ in such a place; a field of a record value in such a place
        (
            "(a b : ℕ) → Dim a b (λ j p. On (keep (p j)))",
            "a b",
            "Dim a b (λ (j : 𝕀). λ p. On (keep (p j)))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → Fams a b (record { fam = λ p. On (keep (p i)) })",
            "a b i",
            "Fams a b record {fam = λ p. On (keep (p i))}",
        ),
        // the implicit argument that types the binder is told by an argument before the λ, or is written
        (
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → AnyFirst l (λ p. On (keep (p i)))",
            "a b l i",
            "AnyFirst l (λ p. On (keep (p i)))",
        ),
        (
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → Any (λ p. On (keep (p i))) l",
            "a b l i",
            "Any (λ p. On (keep (p i))) l",
        ),
        // an end of a type of paths whose base type the text fixes; a component of a tuple there
        (
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → (Line a b → ℕ) [ j = 0 ↦ λ p. keep (p i) | j = 1 ↦ λ p. keep (p i) ]",
            "a b i",
            "Path (Line a b → ℕ) (λ p. keep (p i)) (λ p. keep (p i))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → ((Line a b → ℕ) × ℕ) [ j = 0 ↦ (λ p. keep (p i), a) | j = 1 ↦ (λ p. keep (p i), a) ]",
            "a b i",
            "Path ((Line a b → ℕ) × ℕ) (λ p. keep (p i), a) (λ p. keep (p i), a)",
        ),
        // a base type that mentions the dimension: each end is checked against it at that end
        (
            "(a : ℕ) (s : Lines a) (k : 𝕀) → (i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
            "a s k",
            "(i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
        ),
        // what a case of an `elim` binds, where the text fixes the types of the scrutinee and the motive; the λs with which a case's body begins,
        // also in a case that binds nothing; a λ deeper in a case
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
            "a b v i",
            "On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
        ),
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
            "a b v i",
            "Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
        ),
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
            "a b v i",
            "elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
        ),
        // a path constructor's case; an indexed family, whose field's type mentions an earlier field
        (
            "(a : ℕ) (r : Ring) (i : 𝕀) → Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
            "a r i",
            "Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
        ),
        (
            "(a : ℕ) (v : Steps a) (i : 𝕀) → On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
            "a v i",
            "On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
        ),
        // (not a λ's binder: a dimension that an extension type binds shows its type, so it may stand in the text of a path that is applied)
        (
            "(a : ℕ) (s : Lines a) → (i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
            "a s",
            "(i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    // (the goal's normal form is printed as the goal is, so it reads the same, and is not said beside it)
    let whole = with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "g0").expect("g0");
        d.goals[0].goal_text()
    });
    assert_eq!(whole, "Over a b (λ p. On (keep (p i)))");
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        // (the first arrow ends the telescope that the clause binds)
        let (telescope, result) = ty.split_once(" → ").expect("a telescope");
        again +=
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
    // the two sides of a refusal are held against each other, and are printed without the rule; nor is anything said of what they compute
    // to, which is what they are
    let refused = format!(
        "{PRE}{decls}\nbad : (a : ℕ) (i : 𝕀) → Over a a (λ p. On (keep (p i))) → Over a a (λ p. On (suc (keep (p i))))\nbad a i x = x\n"
    );
    let said = with(&refused, |c| {
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        d.errors[0].message.finding()
    });
    assert!(
        said.contains("`Over a a (λ p. On (suc (keep {A = ℕ} (p i))))`")
            && said.contains("`Over a a (λ p. On (keep {A = ℕ} (p i)))`")
            && !said.contains("computed as far as they go"),
        "{said}"
    );
}

/// What a case of an `elim` binds counts as typed only where the text fixes the motive and the type of the scrutinee.
/// Here the one or the other holds the variable of a λ that stands in a constructor's field, which is no such place: what
/// the case's variable would tell, `keep`'s implicit argument, stays written.
#[test]
fn a_case_types_its_binders_only_where_the_text_fixes_the_motive_and_the_scrutinees_type() {
    let src = format!(
        "{PRE}
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data Ways (a b : ℕ) : Type 0 where
  w0 : Ways a b
  w1 : Line a b → Ways a b

data Hold (a b : ℕ) : Type 0 where
  hold : (Ways a b → ℕ) → Hold a b

Held : (a b : ℕ) → Hold a b → Type 0
Held a b h = ℕ

keep : {{A : Type 0}} → A → A
keep x = x

g : (a b : ℕ) (i : 𝕀) → Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
g a b i = ?

abbrev Pick : (a b : ℕ) → Ways a b → Type 0
Pick a b z = ℕ

m : (a b : ℕ) (v : Ways a b) (i : 𝕀) → Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
m a b v i = ?
"
    );
    let shown = with(&src, |c| [goal(c, "g").1, goal(c, "m").1]);
    assert_eq!(
        shown[0],
        "Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
    );
    // (the scrutinee is of the context; the motive mentions the λ's variable)
    assert_eq!(
        shown[1],
        "Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
    );
}

/// A goal's normal form is said beside it only if something that the reader sees has unfolded. Here the type and its normal form differ in
/// an implicit argument that both leave out, `{A = Foo x}` and `{A = ℕ}`. `x` is the variable of a λ that stands in a constructor's
/// field, so its type is not fixed, and the λ after it types its binder in the normal form alone: the two texts differ
/// in `keep {A = ℕ} (p i)` and `keep (p i)`. The
/// control: an `abbrev` that is written is seen to unfold.
#[test]
fn a_normal_form_that_differs_only_in_what_is_left_out_is_not_said() {
    let src = format!(
        "{PRE}
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data On (n : ℕ) : Type 0 where
  on : On n

abbrev Foo : ℕ → Type 0
Foo n = ℕ

data Bx (A : Type 1) : Type 1 where
  bx : A → Bx A

Hb : Bx (ℕ → Type 0) → Type 1
Hb b = Type 0

Kw : {{A : Type 0}} → A → (Line zero zero → Type 0) → Type 0
Kw w f = ℕ

keep : {{A : Type 0}} → A → A
keep x = x

hidden : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Kw {{A = Foo x}} w (λ p. On (keep (p i)))))
hidden w i = ?

written : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Foo x))
written w i = ?
"
    );
    let [hidden, written] = with(&src, |c| {
        ["hidden", "written"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.goals[0].goal_text()
        })
    });
    assert_eq!(hidden, "Hb (bx (λ x. Kw w (λ p. On (keep {A = ℕ} (p i)))))");
    assert_eq!(
        written,
        "Hb (bx (λ x. Foo x))  (unfolded: Hb (bx (λ x. ℕ)))"
    );
}

/// `vproj` is printed as one writes it, `vproj r v e`, where the text of `v` fixes its type; and the equivalence of a `V` type stands where the
/// text fixes its type, so a λ in it types its binder. Each printed type is then read again, and is the type that
/// was printed.
#[test]
fn vproj_and_the_equivalence_of_a_v_type_are_printed_as_one_writes_them() {
    let decls = "
abbrev Pth : (A : Type 0) → A → A → Type 0
Pth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Pth B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Pth C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

idf : {X : Type 0} → X → X
idf x = x

Is : (B : Type 0) → B → Type 0
Is B b = ℕ
";
    let cases = [
        (
            "(A B : Type 0) (e : Eqv A B) (i : 𝕀) (v : V i A B e)",
            "Is B (vproj i v e)",
            "A B e i v",
            "Is B (vproj i v e)",
        ),
        (
            "(A : Type 0) (c : (b : A) → Contr (Fib A A (λ a. idf a) b)) (i : 𝕀)",
            "V i A A (λ a. idf a, c) → ℕ",
            "A c i",
            "V i A A (λ a. idf a, c) → ℕ",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (telescope, result, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {telescope} → {result}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((telescope, result, binders, expected), shown)) in cases.iter().zip(&shown).enumerate()
    {
        assert_eq!(shown, expected, "{result}");
        again +=
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// How a path constructor is printed: as one writes it, without the level arguments and the parameters of its data
/// type, which the type that is expected of it gives. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it() {
    let decls = "
data Glued {ℓ} (A : Type ℓ) (f : A → A) : Type ℓ where
  inj : A → Glued A f
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]

data At' {ℓ} {A : Type ℓ} {f : A → A} (x : Glued A f) : Type 0 where
  at' : At' x

data Circle : Type 0 where
  point : Circle
  round : (i : 𝕀) → Circle [ i = 0 ↦ point | i = 1 ↦ point ]

data Around (x : Circle) : Type 0 where
  around : Around x

data Ring {ℓ} : Type ℓ where
  spot : Ring
  ring : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]

data Along {ℓ} (x : Ring {ℓ}) : Type 0 where
  along : Along x
";
    let cases = [
        // (a constructor of a type with parameters tells nothing of them, so `At'`'s implicit arguments are written: they give `glue` its
        // parameters)
        (
            "{ℓ}",
            "(A : Type ℓ) (f : A → A) (a : A) (i : 𝕀) → At' {f = f} (glue a i)",
            "A f a i",
            "At' {A = A} {f = f} (glue a i)",
        ),
        ("", "(i : 𝕀) → Around (round i)", "i", "Around (round i)"),
        // (a level, no parameter: `Along {ℓ}` is written, as a constructor tells no level, and gives `ring` its level)
        (
            "{ℓ}",
            "(i : 𝕀) → Along {ℓ} (ring i)",
            "i",
            "Along {ℓ} (ring i)",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {levels} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// So too where a parameter of its data type is not yet known.
/// The metavariable still stands in the print, in the implicit argument that gives the constructor its type. The
/// print is pasted at its own hole; so is one with another field, which must not fit. `gl`: so too where a level is not yet known.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it_where_a_parameter_is_a_metavariable() {
    let text = |filling: &str| {
        format!(
            "{PRE}
data Glued {{ℓ}} (A : Type ℓ) (f : A → A) : Type ℓ where
  inj : A → Glued A f
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]

keep {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} → Glued A f → ℕ
keep x = zero

Pk : ℕ → Type 0
Pk n = ℕ

lem {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} (x : Glued A f) → Pk (keep x) → ℕ
lem x p = zero

g : (a : ℕ) (i : 𝕀) → ℕ
g a i = lem (glue a i) {filling}

data Ring {{ℓ}} : Type ℓ where
  spot : Ring
  loop : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]

keepL {{ℓ}} : Ring {{ℓ}} → ℕ
keepL x = zero

lemL {{ℓ}} : (x : Ring {{ℓ}}) → Pk (keepL x) → ℕ
lemL x p = zero

gl : (i : 𝕀) → ℕ
gl i = lemL (loop i) ?
"
        )
    };
    let shown = with(&text("?"), |c| {
        let stated = goal(c, "g").1;
        (stated.split("  (").next().expect("a first part")).to_string()
    });
    // (the blank stands twice in the term, in `{f = …}` and in the parameter that is not written, so it is bound once)
    assert_eq!(
        shown,
        "let b : ℕ → ℕ = ?1 a i in Pk (keep {A = ℕ} {f = b} (glue a i))"
    );
    // (so too where a LEVEL is open, as in the real prints: it was `loop {?ℓ0} i`)
    let open_level = with(&text("?"), |c| {
        let stated = goal(c, "gl").1;
        (stated.split("  (").next().expect("a first part")).to_string()
    });
    assert_eq!(open_level, "Pk (keepL {?ℓ0} (loop i))");
    let fits = |print: &str| {
        with(
            &text(&format!("{{! let hh : {print} = ?q in hh !}}")),
            |c| {
                let d = c.decls.iter().find(|d| d.name == "g").expect("g");
                let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
                let [probe] = &probes[..] else {
                    panic!("one probe: {:?}", d.goals)
                };
                probe.fits
            },
        )
    };
    assert!(fits(&shown));
    assert!(!fits(&shown.replace("glue a i", "glue (suc a) i")));
}

/// So too inside the `mod _` block that declares its data type, where the block's variables are the first of the type's
/// parameters and the type has more of its own (it was a known fault: `gp f a i`). One whose spelling another data type of the
/// block shares is written behind its type's bare name (it was `lib.M.G.gp`, which is not read). Each printed
/// type is then read again in the block, and is the type that was printed.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it_in_the_block_that_declares_it() {
    let block = "
mod _ (A : Type 0) where
  data G (f : A → A) : Type 0 where
    gi : A → G f
    gp : (a : A) (i : 𝕀) → G f [ i = 0 ↦ gi a | i = 1 ↦ gi (f a) ]

  data OnG {f : A → A} (x : G f) : Type 0 where
    onG : OnG x

  data L {ℓ} (f : A → A) : Type ℓ where
    li : A → L f
    lp : (a : A) (i : 𝕀) → L f [ i = 0 ↦ li a | i = 1 ↦ li (f a) ]

  data OnL {ℓ} {f : A → A} (x : L {ℓ} f) : Type 0 where
    onL : OnL x

  data S1 (f : A → A) : Type 0 where
    s0 : A → S1 f
    sp : (a : A) (i : 𝕀) → S1 f [ i = 0 ↦ s0 a | i = 1 ↦ s0 (f a) ]

  data S2 : Type 0 where
    t0 : S2
    sp : (i : 𝕀) → S2 [ i = 0 ↦ t0 | i = 1 ↦ t0 ]

  data OnS {f : A → A} (x : S1 f) : Type 0 where
    onS : OnS x
";
    let cases = [
        (
            "",
            "(f : A → A) (a : A) (i : 𝕀) → OnG {f = f} (gp a i)",
            "f a i",
            "OnG {f = f} (gp a i)",
        ),
        (
            "{ℓ}",
            "(f : A → A) (a : A) (i : 𝕀) → OnL {ℓ} {f = f} (lp a i)",
            "f a i",
            "OnL {ℓ} {f = f} (lp a i)",
        ),
        (
            "",
            "(f : A → A) (a : A) (i : 𝕀) → OnS {f = f} (sp a i)",
            "f a i",
            "OnS {f = f} (S1.sp a i)",
        ),
    ];
    let mut src = format!("{PRE}{block}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\n  g{k} {levels} : {ty}\n  g{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{block}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\n  back{k} {levels} : {telescope} → {result} → {shown}\n  back{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
    // (under a variable spelled like the type, the type's bare name is not what stands before the constructor's)
    let hidden = format!(
        "{PRE}{block}\n  g : (S1 : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnS {{f = f}} (sp a i)\n  g S1 f a i = ?\n"
    );
    let shown = with(&hidden, |c| goal(c, "g").1);
    assert!(
        shown.contains(".S1.sp a i") && !shown.contains("(S1.sp"),
        "{shown}"
    );
    // (One that shares its spelling with nobody, under a variable spelled like ITSELF, goes behind its type too; it was printed whole,
    // which is not read. What is printed is what the signature writes.)
    let own = format!(
        "{PRE}{block}\n  g : (gp : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnG {{f = f}} (G.gp a i)\n  g = λ gp f a i. ?\n"
    );
    assert_eq!(with(&own, |c| goal(c, "g").1), "OnG {f = f} (G.gp a i)");
}
