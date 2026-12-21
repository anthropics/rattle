// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `cc`, congruence closure over ground equations (spec §4.13, "`cc`"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{BASE}{src}");
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (status, _, said) = verdict(c, n);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
    }
}

fn notes(c: &Checked, n: &str) -> Vec<String> {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    d.notes.iter().map(|(_, m)| m.to_string()).collect()
}

const BASE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

-- abstract: it computes only under an 'unfolding' line
infixl 6 ◌⊕◌
◌⊕◌ : ℕ → ℕ → ℕ
zero ⊕ n = n
suc m ⊕ n = suc (m ⊕ n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

"#;

/// No equation has a direction, and their order does not matter.
#[test]
fn in_any_order_and_either_way_round() {
    let src = r#"mod _ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (a b c d : ℕ) (p : a ≡ b) (q : c ≡ b) (r : c ≡ d) where
  chain : a ≡ d
  chain = cc (r, p, q)

  other-order : a ≡ d
  other-order = cc (q, r, p)

  backward : d ≡ a
  backward = cc (p, q, r)

  under-a-function : f a ≡ f d
  under-a-function = cc (p, q, r)

  in-two-arguments : g a c ≡ g b d
  in-two-arguments = cc (p, r)

  nested : f (g a (f c)) ≡ f (g b (f d))
  nested = cc (r, p)

  under-a-constructor : suc (f a) ≡ suc (f b)
  under-a-constructor = cc p
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "chain",
                "other-order",
                "backward",
                "under-a-function",
                "in-two-arguments",
                "nested",
                "under-a-constructor",
            ],
        );
    });
}

/// The textbook's example: from `f (f (f a)) ≡ a` and `f (f (f (f (f a)))) ≡ a` follows `f a ≡ a`. No rewriting by either equation in one
/// direction gets there.
#[test]
fn what_only_closure_finds() {
    let src = r#"three-and-five : (f : ℕ → ℕ) (a : ℕ) → f (f (f a)) ≡ a → f (f (f (f (f a)))) ≡ a → f a ≡ a
three-and-five f a p q = cc (p, q)
"#;
    with(src, |c| admitted(c, &["three-and-five"]));
}

/// The hypotheses that are paths are equations too; with no list they are the only ones.
#[test]
fn the_hypotheses_are_equations() {
    let src = r#"alone : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → c ≡ b → f a ≡ f c
alone f a b c p q = cc

beside-a-list : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f (a + zero) ≡ f b
beside-a-list f a b p = cc (+-zero a)

-- bound as '_', it cannot be written, and is none
hidden : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f a ≡ f b
hidden f a b _ = cc
"#;
    with(src, |c| {
        admitted(c, &["alone", "beside-a-list"]);
        let (status, kind, said) = verdict(c, "hidden");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        assert!(said.contains("there is no equation"), "{said}");
    });
}

#[test]
fn a_term_and_what_it_computes_to_are_one() {
    let src = r#"-- 'suc a + b' computes to 'suc (a + b)', in which 'a + b' shows
computes : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (suc a + b) ≡ f (suc c)
computes f a b c p = cc p

-- by computation alone
no-step : (a : ℕ) → suc zero + a ≡ suc a
no-step a = cc

-- an abstract definition does not compute
abstract-stays : (f : ℕ → ℕ) (a b c : ℕ) → a ⊕ b ≡ c → f (suc a ⊕ b) ≡ f (suc c)
abstract-stays f a b c p = cc p

-- but under its 'unfolding' line
unfolded : (f : ℕ → ℕ) (a b c : ℕ) → a ⊕ b ≡ c → f (suc a ⊕ b) ≡ f (suc c)
unfolding ◌⊕◌
unfolded f a b c p = cc p
"#;
    with(src, |c| {
        admitted(c, &["computes", "no-step", "unfolded"]);
        let (status, kind, said) = verdict(c, "abstract-stays");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
    });
}

/// What it does not do: find an instance of a lemma. And equations that do not join the sides are told.
#[test]
fn what_it_does_not_do() {
    let src = r#"a-lemma : (f : ℕ → ℕ) (a : ℕ) → f (a + zero) ≡ f a
a-lemma f a = cc +-zero

apart : (a b c : ℕ) → a ≡ b → a ≡ c
apart a b c p = cc p

a-number : (a : ℕ) → a ≡ a
a-number a = cc a
"#;
    with(src, |c| {
        let (_, _, said) = verdict(c, "a-number");
        assert!(
            said.contains("is no equation") && !said.contains("explicit arguments"),
            "{said}"
        );
        let (status, kind, said) = verdict(c, "a-lemma");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{said}"
        );
        assert!(
            said.contains("does not fill in a lemma's explicit arguments"),
            "{said}"
        );
        let (status, kind, said) = verdict(c, "apart");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        assert!(said.contains("do not join"), "{said}");
    });
}

/// The goal is a path, fully determined.
#[test]
fn the_goal_is_a_determined_path() {
    let src = r#"no-path : (a : ℕ) → ℕ
no-path a = cc

-- the call waits for the rest of the application, which decides the blanks (spec §4.5, "A check waits for its type")
waits : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (a b : ℕ) → a ≡ b → a ≡ b
waits tr a b p = tr _ _ _ (cc p) refl

-- nothing decides this one
open-goal : (tk : (b : ℕ) → zero ≡ b → ℕ) → ℕ
open-goal tk = tk _ cc

-- a path over a line of types that varies
over-a-line : (A : 𝕀 → Type 0) (a : A 0) (b : A 1) → ((i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]) → (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
over-a-line A a b p = cc
"#;
    with(src, |c| {
        for n in ["no-path", "over-a-line"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNeedsPath)),
                "{n}: {said}"
            );
        }
        admitted(c, &["waits"]);
        let (status, kind, said) = verdict(c, "open-goal");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
    });
}

/// An entry that did nothing is told.
#[test]
fn an_idle_entry_is_told() {
    let src = r#"idle : (f : ℕ → ℕ) (a b c d : ℕ) (p : a ≡ b) (q : c ≡ d) → f a ≡ f b
idle f a b c d p q = cc (p, q)
"#;
    with(src, |c| {
        admitted(c, &["idle"]);
        let notes = notes(c, "idle");
        assert!(
            notes.iter().any(|m| m.contains("`cc` took no step by `q`")),
            "{notes:?}"
        );
    });
}

/// Only the kernel refuses the level in the value of `{n}`. The step by the entry lies in a field that the proof drops.
#[test]
fn an_entry_that_the_proof_drops_is_put_to_the_kernel() {
    let src = r#"ign : {n : ℕ} {X : Type 0} → suc n ≡ suc n → X → X
ign p x = x

idl {ℓ} : ℕ → ℕ
idl n = n

abbrev up {ℓ} : ℕ
up = suc (idl {ℓ + 5} zero)

mod _ (r s : ℕ × ℕ) (x z y : ℕ) (e : x ≡ z) where
  right : r ≡ (x, y) → s ≡ (z, y) → r.1 ≡ s.1
  right h k = cc (ign (refl {a = up {16777211}}) e)

  wrong : r ≡ (x, y) → s ≡ (z, y) → r.1 ≡ s.1
  wrong h k = cc (ign (refl {a = up {16777212}}) e)
"#;
    with(src, |c| {
        admitted(c, &["right"]);
        assert_eq!(verdict(c, "wrong").0, Status::Rejected);
    });
}

/// `q.pt` is a `Box`, and the field of the equal record is a number.
#[test]
fn a_field_is_not_read_at_the_type_of_another_records() {
    let src = r#"record Pt : Type 1 where
  car : Type 0
  pt : car

data Box : Type 0 where
  box : ℕ → Box

abbrev q : Pt
q = record { car = Box; pt = box zero }

it : (k : Box → ℕ) (x : ℕ) → q ≡ record { car = ℕ; pt = zero } → box (k (box zero)) ≡ box x → k q.pt ≡ x
it k x e d = cc
"#;
    with(src, |c| admitted(c, &["it"]));
}

/// The parts of two terms that are one by congruence are turned into one another side by side. So an argument moves together with the
/// argument that its type depends on, and a term that stands at many places is rewritten at all of them in one step.
#[test]
fn the_parts_move_side_by_side() {
    let src = r#"moves : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (a b c : ℕ) (v : (n : ℕ) → W n) → a ≡ b → c ≡ b → h a (v a) ≡ h c (v c)
moves W h a b c v p q = cc (p, q)

abbrev d : (ℕ → ℕ → ℕ) → ℕ → ℕ
d g x = g x x

-- as it computes, 'a' stands at 256 places
many : (g : ℕ → ℕ → ℕ) (a b : ℕ) → a ≡ b → d g (d g (d g (d g (d g (d g (d g (d g a))))))) ≡ d g (d g (d g (d g (d g (d g (d g (g b b)))))))
many g a b p = cc p

-- the index goes from 'a' to 'b' by e1 and e3, while 'v a' and 'v b' are joined through 'v d': the two still move together
through-another : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (v : (n : ℕ) → W n) (a b c d y : ℕ) (w : W d) (e1 : a ≡ c) (e2 : c ≡ d) (e3 : c ≡ b) (k1 : v d ≡ w) (k2 : suc d ≡ y) → h a (v a) ≡ h b (v b)
through-another W h v a b c d y w e1 e2 e3 k1 k2 = cc (e1, e2, e3, k1, k2)

the-other-order : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (v : (n : ℕ) → W n) (a b c d y : ℕ) (w : W d) (e1 : a ≡ c) (e2 : c ≡ d) (e3 : c ≡ b) (k1 : v d ≡ w) (k2 : suc d ≡ y) → h a (v a) ≡ h b (v b)
the-other-order W h v a b c d y w e1 e2 e3 k1 k2 = cc (e3, e1, e2, k1, k2)

-- the argument takes a step of its own first, and the index waits for it
a-step-of-its-own : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (u v : (n : ℕ) → W n) (a b : ℕ) (e : a ≡ b) (q : v a ≡ u a) → h a (v a) ≡ h b (u b)
a-step-of-its-own W h u v a b e q = cc (e, q)

data Box : ℕ → Type 0 where
  mk : (n : ℕ) → Box n

abbrev vv : (n : ℕ) → Box n
vv n = mk n

-- likewise where the argument is first written anew as it computes
computed-first : (h : (n : ℕ) → Box n → ℕ) (a c : ℕ) (e : a ≡ c) → h a (vv a) ≡ h c (mk c)
computed-first h a c e = cc e
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "moves",
                "many",
                "through-another",
                "the-other-order",
                "a-step-of-its-own",
                "computed-first",
            ],
        );
        let d = c.decls.iter().find(|d| d.name == "many").unwrap();
        assert!(d.steps.elaboration < 200_000, "{}", d.steps.elaboration);
    });
}

#[test]
fn one_spelling_at_two_types_is_two_terms() {
    let src = r#"-- (the path constructor: without it `l` and `r` are apart, and `cc` proves anything from `l ≡ r`)
data Two (A : Type 0) : Type 0 where
  l : Two A
  r : Two A
  seg : (i : 𝕀) → Two A [ i = 0 ↦ l | i = 1 ↦ r ]

mod _ (p : ◌≡◌ {A = Two ℕ} l r) (q : ◌≡◌ {A = Two (Two ℕ)} l r) where
  one-order : ◌≡◌ {A = Two (Two ℕ)} l r
  one-order = cc (p, q)

  the-other : ◌≡◌ {A = Two (Two ℕ)} l r
  the-other = cc (q, p)

  the-hypotheses : ◌≡◌ {A = Two ℕ} l r
  the-hypotheses = cc

at-the-other-type : ◌≡◌ {A = Two ℕ} l r → ◌≡◌ {A = Two (Two ℕ)} l r
at-the-other-type p = cc p

-- the head of the application is a path application, which tells its type as a name does
under-a-path-application : (f g : Two ℕ → ℕ) (p : f ≡ g) (x : Two ℕ) → l ≡ x → (i : 𝕀) → p i l ≡ p i x
under-a-path-application f g p x h i = cc h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "one-order",
                "the-other",
                "the-hypotheses",
                "under-a-path-application",
            ],
        );
        let (status, kind, said) = verdict(c, "at-the-other-type");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
    });
}

/// The parts of a pair or a record value are places. A `←` says nothing. An entry may stand twice. A name `cc` of one's own hides `Prim`'s.
#[test]
fn small_things() {
    let src = r#"in-a-pair : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ c → ◌≡◌ {A = ℕ × ℕ} (f a, b) (f c, b)
in-a-pair f a b c p = cc p

arrow : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) → f a ≡ f b
arrow f a b p = cc (← p)

twice : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) → f a ≡ f b
twice f a b p = cc (p, p)

hidden-name : (cc : ℕ) → ℕ
hidden-name cc = cc

among-arguments : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (a b c : ℕ) (p : a ≡ b) (q : b ≡ c) → a ≡ c
among-arguments tr a b c p q = tr a b c (cc) (cc)

-- the type's parameter is what is rewritten: 'none' at 'Opt A' and at 'Opt B' are built alike once 'A' and 'B' are of one class
data Opt (A : Type 0) : Type 0 where
  none : Opt A

a-parameter : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) → A ≡ B → len A none ≡ len B none
a-parameter len A B e = cc e
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "in-a-pair",
                "arrow",
                "twice",
                "hidden-name",
                "among-arguments",
                "a-parameter",
            ],
        );
        assert!(notes(c, "twice").is_empty(), "{:?}", notes(c, "twice"));
    });
}

#[test]
fn two_proofs_of_one_equation() {
    let src = r#"abbrev id' : ℕ → ℕ
id' n = n

abbrev T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc _) = ℕ

mod _ (P : ℕ → Type 0) (s : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (a b : ℕ) where
  with-both : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  with-both w p = cc (w, p)

  the-other-way-round : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  the-other-way-round w p = cc (p, w)

  bare : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  bare w p = cc

  bare-the-other-way-round : a ≡ b → s a ≡ s b → g a (v (s a)) ≡ g b (v (s b))
  bare-the-other-way-round p w = cc

  by-two-steps : (c : ℕ) → s a ≡ s b → a ≡ s (s c) → s (s c) ≡ b → g a (v (s a)) ≡ g b (v (s b))
  by-two-steps c w p q = cc

  by-computation : s a ≡ s b → id' a ≡ id' b → g a (v (s a)) ≡ g b (v (s b))
  by-computation w p = cc

  with-one : a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  with-one p = cc p

mod _ (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) where
  the-types-bear-the-larger : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  the-types-bear-the-larger w p = cc

  the-same-listed : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  the-same-listed w p = cc (p, w)

  and-not-the-smaller : suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  and-not-the-smaller p = cc
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "with-both",
                "the-other-way-round",
                "bare",
                "bare-the-other-way-round",
                "by-two-steps",
                "by-computation",
                "with-one",
                "the-types-bear-the-larger",
                "the-same-listed",
            ],
        );
        // (a listed entry by which no step goes is told)
        assert!(
            notes(c, "with-both")
                .iter()
                .any(|n| n.contains("took no step by `w`")),
            "{:?}",
            notes(c, "with-both")
        );
        // (where no equation can be done without, the refusal is the first attempt's)
        let (status, kind, said) = verdict(c, "and-not-the-smaller");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{said}"
        );
        assert!(said.contains("is not well typed"), "{said}");
    });
}

#[test]
fn how_far_the_further_attempts_reach() {
    let src = r#"abbrev T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc _) = ℕ

abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev pow2 : ℕ → ℕ
pow2 zero = suc zero
pow2 (suc n) = double (pow2 n)

data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev even : ℕ → Bool
even zero = tt
even (suc zero) = ff
even (suc (suc n)) = even n

abbrev thirty-two : ℕ
thirty-two = double (double (double (double (double (suc zero)))))

abbrev lem : (u : ℕ → ℕ) → {x : ℕ} → u x ≡ u x
lem u = refl

abbrev id' : ℕ → ℕ
id' n = n

mod _ (P : ℕ → Type 0) (s u : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (g3 : (n : ℕ) → P (s n) → P (u n) → ℕ) (a b : ℕ) where
  a-long-chain : (c1 c2 c3 c4 c5 c6 c7 : ℕ) → s a ≡ s b → a ≡ c1 → c1 ≡ c2 → c2 ≡ c3 → c3 ≡ c4 → c4 ≡ c5 → c5 ≡ c6 → c6 ≡ c7 → c7 ≡ b → g a (v (s a)) ≡ g b (v (s b))
  a-long-chain c1 c2 c3 c4 c5 c6 c7 w p1 p2 p3 p4 p5 p6 p7 p8 = cc

  two-of-one-kind : s a ≡ s b → s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  two-of-one-kind w w' p = cc

  two-at-two-places : s a ≡ s b → u a ≡ u b → a ≡ b → g3 a (v (s a)) (v (u a)) ≡ g3 b (v (s b)) (v (u b))
  two-at-two-places w x p = cc

  an-entry-waits : s a ≡ s b → a ≡ b → g3 a (v (s a)) (v (u a)) ≡ g3 b (v (s b)) (v (u b))
  an-entry-waits w p = cc (lem u)

mod _ (R : (k : ℕ) → T k → Type 0) (t : (n : ℕ) → T n) (r : (k : ℕ) → (x : T k) → R k x) (G : (k : ℕ) → R k (t k) → ℕ) (H : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (m n : ℕ) where
  one-half : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  one-half w p = cc

  the-other-half : t (suc m) ≡ t (suc n) → suc m ≡ suc n → G (suc m) (r (suc m) (t (suc m))) ≡ G (suc n) (r (suc n) (t (suc n)))
  the-other-half w p = cc

  both-halves : t (suc m) ≡ t (suc n) → suc m ≡ suc n → H (f (t (suc m))) (G (suc m) (r (suc m) (t (suc m)))) ≡ H (f (t (suc n))) (G (suc n) (r (suc n) (t (suc n))))
  both-halves w p = cc

mod _ (t : (n : ℕ) → T n) (F : ℕ → Bool → ℕ) (m n : ℕ) where
  beside-a-huge-term : suc m ≡ suc n → F (t (suc m)) (even (pow2 thirty-two)) ≡ F (t (suc n)) (even (pow2 thirty-two))
  beside-a-huge-term p = cc

  the-same-after-one-form-was-read : suc m ≡ suc n → F (t (id' (suc m))) (even (pow2 thirty-two)) ≡ F (t (suc n)) (even (pow2 thirty-two))
  the-same-after-one-form-was-read p = cc

mod _ (P : ℕ → Type 0) (s : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (H : ℕ → Bool → ℕ) (a b : ℕ) where
  one-order-of-the-binders : s a ≡ s b → a ≡ b → H (g (id' a) (v (s a))) (even (pow2 thirty-two)) ≡ H (g b (v (s b))) (even (pow2 thirty-two))
  one-order-of-the-binders w p = cc

  the-other-order : a ≡ b → s a ≡ s b → H (g (id' a) (v (s a))) (even (pow2 thirty-two)) ≡ H (g b (v (s b))) (even (pow2 thirty-two))
  the-other-order p w = cc

mod _ (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) where
  wants-a-form-that-the-first-attempt-did-not : suc m ≡ suc n → t (id' (suc m)) ≡ t (suc n) → f (t (suc m)) ≡ f (t (suc n))
  wants-a-form-that-the-first-attempt-did-not p w = cc

  which-is-found-without-the-other : t (id' (suc m)) ≡ t (suc n) → f (t (suc m)) ≡ f (t (suc n))
  which-is-found-without-the-other w = cc

  an-entry-waits-in-vain : suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  an-entry-waits-in-vain p = cc (lem f)
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "a-long-chain",
                "two-of-one-kind",
                "two-at-two-places",
                "an-entry-waits",
                "one-half",
                "the-other-half",
                "one-order-of-the-binders",
                "the-other-order",
                "which-is-found-without-the-other",
            ],
        );
        for name in [
            "an-entry-waits-in-vain",
            "both-halves",
            "beside-a-huge-term",
            "the-same-after-one-form-was-read",
            "wants-a-form-that-the-first-attempt-did-not",
        ] {
            let (status, kind, said) = verdict(c, name);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
                "{name}: {said}"
            );
            // (the refusal says what was tried)
            let tried = match name {
                "an-entry-waits-in-vain" => {
                    "did not try again without one of the proof's equations, since an entry leaves an argument open"
                }
                _ => "tried again without each of the proof's equations in turn",
            };
            assert!(said.contains(tried), "{name}: {said}");
        }
    });
}

/// An η pair that still waited when the first attempt's sides were joined is joined in a further attempt, if the sides are
/// apart without it. Here `w` joins the sides at once, ill typed; without `w` they are joined by `p` only once `λ x. c x` and `c` are one. The
/// pairs stay waiting: an attempt whose sides are joined without them does not take them because an earlier one did. (In the second
/// block, with `p` bound last, the attempt without `p` comes first, takes the pair and fails; the attempt without `w` must not have it,
/// or `v (m a z)` moves by `short` and `long` and not by `p`. With `w` bound last the attempt without `w` comes first: a control.)
#[test]
fn a_further_attempt_has_the_eta_pairs_that_waited() {
    let src = r#"mod _ (P : ℕ → Type 0) (φ : (ℕ → ℕ) → ℕ → ℕ) (c : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (φ c n) → ℕ) (a b : ℕ) where
  without-the-idle-one : a ≡ b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  without-the-idle-one p = cc

  with-it : a ≡ b → φ (λ x. c x) a ≡ φ c b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  with-it p w = cc

  with-it-bound-first : φ (λ x. c x) a ≡ φ c b → a ≡ b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  with-it-bound-first w p = cc

mod _ (P : ℕ → Type 0) (m : ℕ → ℕ → ℕ) (z : ℕ) (h : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (m n z) → ℕ) (a b : ℕ) where
  each-attempt-decides-for-itself : (λ x. m b x) ≡ h → m a ≡ h → a ≡ b → m a z ≡ m b z → g a (v (m a z)) ≡ g b (v (m b z))
  each-attempt-decides-for-itself long short p w = cc

  whichever-is-bound-last : (λ x. m b x) ≡ h → m a ≡ h → m a z ≡ m b z → a ≡ b → g a (v (m a z)) ≡ g b (v (m b z))
  whichever-is-bound-last long short w p = cc
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "without-the-idle-one",
                "with-it",
                "with-it-bound-first",
                "each-attempt-decides-for-itself",
                "whichever-is-bound-last",
            ],
        )
    });
}

/// The reading-off of a further proof is given up past the bound of steps. Here the short proof, by `p`, is ill typed, and
/// without `p` the sides are joined by a chain whose way doubles at each level. The refusal stays a refusal, and
/// says where `cc` stopped.
#[test]
fn the_reading_off_of_a_further_proof_is_bounded() {
    let tower =
        |f: &str, n: usize, x: &str| format!("{}{x}{}", format!("{f} (").repeat(n), ")".repeat(n));
    let levels = 20;
    let steps: Vec<String> = (1..=levels)
        .map(|i| {
            format!(
                "h ({}) ≡ k ({})",
                tower("k", i - 1, "d"),
                tower("h", i - 1, "c")
            )
        })
        .collect();
    let names: Vec<String> = (1..=levels).map(|i| format!("e{i}")).collect();
    let src = format!(
        "abbrev T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc _) = ℕ

mod _ (t : (n : ℕ) → T n) (f h k : ℕ → ℕ) (m n c d : ℕ) where
  doubling : c ≡ d → {} → t (suc m) ≡ {} → t (suc n) ≡ {} → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  doubling e0 {} ea ed p = cc
",
        steps.join(" → "),
        tower("h", levels, "c"),
        tower("k", levels, "d"),
        names.join(" "),
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "doubling");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{said}"
        );
        assert!(
            said.contains("and stopped after the 1,000,000 steps that it has for that"),
            "{said}"
        );
    });
}

#[test]
fn the_order_of_the_parts_is_tried() {
    let src = r#"data Opt (A : Type 0) : Type 0 where
  none : Opt A
  some : A → Opt A

mod _ (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt A) (h : B ≡ A) (p : none ≡ ys) where
  left-first : len B none ≡ len A ys
  left-first = cc (h, p)

  right-first : len A ys ≡ len B none
  right-first = cc (h, p)
"#;
    with(src, |c| admitted(c, &["left-first", "right-first"]));
}

/// A term may compute to little though a part of it computes to much: the part's normal form is too long to read and is left out, and
/// the term's is read all the same.
#[test]
fn a_term_may_compute_to_little() {
    let src = r#"abbrev double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev pow2 : ℕ → ℕ
pow2 zero = suc zero
pow2 (suc n) = double (pow2 n)

data Bool : Type 0 where
  tt : Bool
  ff : Bool

abbrev even : ℕ → Bool
even zero = tt
even (suc zero) = ff
even (suc (suc n)) = even n

little : (f : Bool → ℕ) → f (even (pow2 (double (double (double (double (suc zero))))))) ≡ f tt
little f = cc
"#;
    with(src, |c| admitted(c, &["little"]));
}

#[test]
fn the_forms_in_between() {
    let src = r#"abbrev inner : ℕ → ℕ → ℕ
inner c = λ x. x + c

abbrev outer : ℕ → ℕ → ℕ → ℕ
outer a b = inner (a + b)

abbrev outermost : ℕ → ℕ → ℕ → ℕ
outermost a b = outer a b

once : (a b c : ℕ) → a + b ≡ c → outer a b ≡ inner c
once a b c p = cc p

twice : (a b c : ℕ) → a + b ≡ c → outermost a b ≡ inner c
twice a b c p = cc p

-- a part of an opened form is opened in its turn
abbrev sum : ℕ → ℕ → ℕ
sum a b = a + b

abbrev by-sum : ℕ → ℕ → ℕ → ℕ
by-sum a b = inner (sum a b)

a-part : (a b c : ℕ) → a + b ≡ c → by-sum a b ≡ inner c
a-part a b c p = cc p
"#;
    with(src, |c| admitted(c, &["once", "twice", "a-part"]));
}

/// `cc` reads a projection's type off its record's, and does not type the projected term again.
#[test]
fn a_projected_term_is_not_typed_again() {
    let deep = |x: &str| format!("(g {}{x}{}).r.x", "(f ".repeat(300), ")".repeat(300));
    let src = format!(
        "record Rx : Type 0 where\n  x : ℕ\n\nrecord Sx : Type 0 where\n  r : Rx\n
it : (f : ℕ → ℕ) (g : ℕ → Sx) (a b : ℕ) → a ≡ b → {} ≡ {}\nit f g a b e = cc\n",
        deep("a"),
        deep("b")
    );
    with(&src, |c| {
        let d = c.decls.last().expect("declared");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(d.steps.elaboration < 21_500, "{:?}", d.steps);
    });
}

/// The forms in between have a share of steps of their own. A long chain of openings ends there and not at the declaration's limit,
/// and an idle hypothesis's chain does not starve the goal's normal forms.
#[test]
fn the_forms_in_between_have_their_own_share() {
    let src = r#"abbrev g : ℕ → ℕ
g y = y

abbrev iter : ℕ → ℕ → ℕ
iter zero x = x
iter (suc n) x = g (iter n x)

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))

a-long-chain : (x : ℕ) → iter many x ≡ suc x
a-long-chain x = cc

an-idle-hypothesis : (k : (ℕ → ℕ) → ℕ) (x : ℕ) → iter many x ≡ iter many x → k (λ z. g z) ≡ k (λ z. z)
an-idle-hypothesis k x h = cc
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "a-long-chain");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        admitted(c, &["an-idle-hypothesis"]);
    });
}

#[test]
fn an_open_implicit_argument_is_found_in_the_terms() {
    let src = r#"abbrev zero-right : {n : ℕ} → n + zero ≡ n
zero-right {n} = +-zero n

in-the-goal : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
in-the-goal f k = cc zero-right

-- by its right side there is nothing to go by: a bare open argument fits everything, and is not tried
in-another-equation : (f : ℕ → ℕ) (k m : ℕ) → m ≡ k + zero → f m ≡ f k
in-another-equation f k m p = cc (zero-right, p)

-- the place shows only once a definition has been opened
abbrev wrap : ℕ → ℕ
wrap k = k + zero

after-an-opening : (f : ℕ → ℕ) (k : ℕ) → f (wrap k) ≡ f k
after-an-opening f k = cc zero-right

-- two places fit, and it is the second that serves
the-second-place : (g : ℕ → ℕ → ℕ) (a b : ℕ) → g (a + zero) b ≡ g (a + zero) (b + zero)
the-second-place g a b = cc zero-right

-- both are wanted
both-places : (g : ℕ → ℕ → ℕ) (a b : ℕ) → g (a + zero) (b + zero) ≡ g a b
both-places g a b = cc zero-right

-- an argument of the entry has solved one open argument by another: 'refl' makes '?u' '?x'
abbrev pick : ℕ → ℕ → ℕ → ℕ
pick zero x y = x
pick (suc _) x y = y

abbrev pick-congr : (n m : ℕ) {x y u v : ℕ} → n ≡ m → x ≡ u → y ≡ v → pick n x y ≡ pick m u v
pick-congr n m p q r = λ i. pick (p i) (q i) (r i)

one-by-another : (n k : ℕ) → pick (n + zero) zero k ≡ pick n zero k
one-by-another n k = cc (pick-congr (n + zero) n (+-zero n) refl refl)

-- an open type argument, and a level, show only in the type of what stands for another argument
abbrev pickL {ℓ} : {A : Type ℓ} → ℕ → A → A → A
pickL zero x y = x
pickL (suc _) x y = y

abbrev pickL-congr {ℓ} : {A : Type ℓ} (n m : ℕ) {x y u v : A} → n ≡ m → x ≡ u → y ≡ v → pickL n x y ≡ pickL m u v
pickL-congr n m p q r = λ i. pickL (p i) (q i) (r i)

a-type-too : (n k : ℕ) → pickL (n + zero) zero k ≡ pickL n zero k
a-type-too n k = cc (pickL-congr (n + zero) n (+-zero n) refl refl)

the-type-written : (n k : ℕ) → pickL (n + zero) zero k ≡ pickL n zero k
the-type-written n k = cc (pickL-congr {A = ℕ} (n + zero) n (+-zero n) refl refl)

two-of-it : (g : ℕ → ℕ → ℕ) (n k : ℕ) → g (pickL (n + zero) zero k) (pickL (n + zero) k zero) ≡ g (pickL n zero k) (pickL n k zero)
two-of-it g n k = cc (pickL-congr (n + zero) n (+-zero n) refl refl)

abbrev Sel : ℕ → Type 0
Sel zero = ℕ
Sel (suc _) = ℕ

abbrev sel-congr : (n m : ℕ) {k : ℕ} → n ≡ m → k ≡ k → Sel k → pickL n k k ≡ pickL m k k
sel-congr n m {k} p q s = λ i. pickL (p i) k k

-- such an entry cannot be copied (its last argument waits for its type), so the proof may take one instance of it only
one-of-it : (n : ℕ) → pickL (n + zero) zero zero ≡ pickL n zero zero
one-of-it n = cc (sel-congr (n + zero) n (+-zero n) refl n)

two-of-one-that-cannot-be-copied : (g : ℕ → ℕ → ℕ) (n : ℕ) → g (pickL (n + zero) 0 0) (pickL (n + zero) 1 1) ≡ g (pickL n 0 0) (pickL n 1 1)
two-of-one-that-cannot-be-copied g n = cc (sel-congr (n + zero) n (+-zero n) refl n)

no-place : (f : ℕ → ℕ) (k m : ℕ) → k ≡ m → f k ≡ f m
no-place f k m p = cc (p, zero-right)
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "in-the-goal",
                "in-another-equation",
                "after-an-opening",
                "the-second-place",
                "both-places",
                "one-by-another",
                "a-type-too",
                "the-type-written",
                "two-of-it",
                "one-of-it",
            ],
        );
        let (status, kind, said) = verdict(c, "two-of-one-that-cannot-be-copied");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("can use it at one place only"), "{said}");
        let (status, kind, said) = verdict(c, "no-place");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(
            said.contains("none of those is an instance of a side of this entry"),
            "{said}"
        );
    });
}

/// After a step: a term that is stuck on a part computes once the equations have joined that part to a constructor's application, a numeral
/// or a record value. It is written anew with that in the part's place.
#[test]
fn it_computes_again_after_a_step() {
    let src = r#"abbrev pick : ℕ → ℕ → ℕ → ℕ
pick zero x y = x
pick (suc _) x y = y

a-constructor : (n x y : ℕ) → n ≡ zero → pick n x y ≡ x
a-constructor n x y p = cc p

with-arguments : (n m x y : ℕ) → n ≡ suc m → pick n x y ≡ y
with-arguments n m x y p = cc p

-- deep in the term
deep : (f : ℕ → ℕ) (n x y : ℕ) → n ≡ zero → f (pick n x y) ≡ f x
deep f n x y p = cc p

-- what it computes to is stuck in its turn, on a part that another equation has joined
twice : (n m x y : ℕ) → n ≡ zero → m ≡ zero → pick n (pick m x y) y ≡ x
twice n m x y p q = cc (p, q)

-- a projection of what has been joined to a pair
a-pair : (A : Type 0) (w : A × A) (a b : A) → w ≡ (a, b) → w.0 ≡ a
a-pair A w a b p = cc p

-- a projection of a record value is not written into a bigger term, where a later line would hold it
abbrev first-if-zero : ℕ → ℕ → ℕ
first-if-zero x zero = x
first-if-zero x (suc _) = zero

both-fields : (w : ℕ × ℕ) (a b : ℕ) → w ≡ (a, b) → b ≡ zero → first-if-zero w.0 w.1 ≡ a
both-fields w a b p q = cc (p, q)

-- the class has another record value, which is reached only by a step inside the first: that one is not put under the projection
another-record : (w : ℕ × ℕ) (a a' b : ℕ) (g : ℕ × ℕ → ℕ) → g (a', b) ≡ g (a', b) → a ≡ a' → w ≡ (a, b) → w.0 ≡ a
another-record w a a' b g u s p = cc (u, s, p)

and-on : (w : ℕ × ℕ) (a a' b : ℕ) (g : ℕ × ℕ → ℕ) → g (a', b) ≡ g (a', b) → a ≡ a' → w ≡ (a, b) → w.0 ≡ a'
and-on w a a' b g u s p = cc (u, s, p)

-- joined to what is no constructor's application, it stays stuck
no-constructor : (n m x y : ℕ) → n ≡ m → pick n x y ≡ x
no-constructor n m x y p = cc p
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "a-constructor",
                "with-arguments",
                "deep",
                "twice",
                "a-pair",
                "both-fields",
                "another-record",
                "and-on",
            ],
        );
        let (status, kind, said) = verdict(c, "no-constructor");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
    });
}

/// A term and its η-long form are one. An implicit argument that unification solves under a binder comes out long,
/// `λ x. g x` for `g`, and the goal has it short; a lemma about `(x, y)` is cited at `(p.0, p.1)`, and the goal has `p`. The kernel's conversion
/// has both rules, so no line of the proof is made for it. The two are joined after all else that there is to merge, and only while the
/// goal's sides are apart: so where the equations alone join the sides, no way goes by it.
#[test]
fn a_term_and_its_eta_long_form_are_one() {
    let src = r#"record Box : Type 0 where
  fst : ℕ
  snd : ℕ

record Other : Type 0 where
  fst : ℕ
  snd : ℕ

mod _ (P : ℕ → Type 0) (k : (ℕ → ℕ) → ℕ → ℕ) (lem' : (f : ℕ → ℕ) → ((a : ℕ) → P (f a)) → (a : ℕ) → k f a ≡ a) (g : ℕ → ℕ) (hg : (a : ℕ) → P (g a)) where
  lem : {f : ℕ → ℕ} → ((a : ℕ) → P (f a)) → (a : ℕ) → k f a ≡ a
  lem {f} h a = lem' f h a

  solved-under-a-binder : (a : ℕ) → k g a ≡ a
  solved-under-a-binder a = cc ((lem hg a))

  written-long : (a : ℕ) → k g a ≡ a
  written-long a = cc ((lem {f = λ x. g x} hg a))

  written-short : (a : ℕ) → k g a ≡ a
  written-short a = cc ((lem {f = g} hg a))

mod _ (K : (ℕ → ℕ → ℕ) → ℕ) (m : ℕ → ℕ → ℕ) (c : ℕ) where
  two-binders : K (λ x y. m x y) ≡ c → K m ≡ c
  two-binders e = cc

  not-the-same-function : K (λ x y. m y x) ≡ c → K m ≡ c
  not-the-same-function e = cc

mod _ (F : ℕ × ℕ → ℕ) (G : ℕ → ℕ → ℕ) (lemp : (x y : ℕ) → F (x, y) ≡ G x y) where
  a-pair : (p : ℕ × ℕ) → F p ≡ G p.0 p.1
  a-pair p = cc ((lemp p.0 p.1))

  not-that-pair : (p : ℕ × ℕ) → F (p.1, p.0) ≡ zero → F p ≡ zero
  not-that-pair p e = cc

mod _ (F : Box → ℕ) (c : ℕ) where
  a-record : (b : Box) → F (record { fst = b.fst; snd = b.snd }) ≡ c → F b ≡ c
  a-record b e = cc

  of-another-record-type : (T : (A : Type 0) → A → ℕ) (h : ◌≡◌ {A = Type 0} Box Other) (o : Other) (x : ℕ) → T Box (record { fst = o.fst; snd = o.snd }) ≡ x → T Other o ≡ x
  of-another-record-type T h o x e = cc

record Small : Type 0 where
  fst : ℕ

mod _ (q : Small) (b : Box) where
  a-record-value-of-another-terms-projections-is-one-like-any : q ≡ record { fst = b.fst } → q.fst ≡ b.fst
  a-record-value-of-another-terms-projections-is-one-like-any e = cc

mod _ (f h g : ℕ → ℕ) (a b : ℕ) where
  the-long-form-does-not-come-to-stand-as-a-function : (λ x. f x) ≡ h → f ≡ h → g a ≡ b → f (g a) ≡ h b
  the-long-form-does-not-come-to-stand-as-a-function long short arg = cc

mod _ (F : ℕ × ℕ → ℕ) (c x y : ℕ) (p q : ℕ × ℕ) where
  a-projection-computes-past-the-long-form : p ≡ q → q ≡ (x, y) → F (p.0, p.1) ≡ c → p.0 ≡ x
  a-projection-computes-past-the-long-form e1 e2 e3 = cc
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "solved-under-a-binder",
                "written-long",
                "written-short",
                "two-binders",
                "a-pair",
                "a-record",
                "a-record-value-of-another-terms-projections-is-one-like-any",
                "the-long-form-does-not-come-to-stand-as-a-function",
                "a-projection-computes-past-the-long-form",
            ],
        );
        for name in [
            "not-the-same-function",
            "not-that-pair",
            "of-another-record-type",
        ] {
            let (status, kind, said) = verdict(c, name);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{name}: {said}"
            );
        }
    });
}

/// Where a step writes a λ or a record value at a head, where the kernel must infer a type, and a further step of the head's follows, no
/// line of a sibling's is made between the two. In the first text the way from `f` to `g` goes through `λ x. x`,
/// the normal form of `F` and of `G`, while `k f` moves beside it. In the second it goes through the η-long form, of which `long`
/// speaks, while `g a` moves beside it: the equations join the sides by `long` before `W h` is opened. The third is the second with no
/// `short` at all. The fourth is the second under a projection, with a pair. In the fifth `long` is taken forward at one place
/// and backward at another.
#[test]
fn no_siblings_line_between_a_lambda_written_at_a_head_and_the_heads_next_step() {
    let src = r#"abbrev F : ℕ → ℕ
F = λ x. x

abbrev G : ℕ → ℕ
G = λ x. x

abbrev W : (ℕ → ℕ) → ℕ → ℕ
W k = k

abbrev Wp : ℕ × ℕ → ℕ × ℕ
Wp r = r

through-a-normal-form : (f g : ℕ → ℕ) (k : (ℕ → ℕ) → ℕ) (d : ℕ) → f ≡ F → g ≡ G → k F ≡ d → f (k f) ≡ g d
through-a-normal-form f g k d e1 e2 e5 = cc

mod _ (f h g : ℕ → ℕ) (a b : ℕ) (long : ◌≡◌ {A = ℕ → ℕ} (λ x. f x) h) (short : f ≡ W h) (arg : g a ≡ b) where
  through-the-long-form : f (g a) ≡ h b
  through-the-long-form = cc

mod _ (f h g : ℕ → ℕ) (a b : ℕ) (long : ◌≡◌ {A = ℕ → ℕ} (λ x. f x) h) (arg : g a ≡ b) where
  with-no-other-way-at-all : f (g a) ≡ h b
  with-no-other-way-at-all = cc

mod _ (G' : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a b : ℕ) (p q : ℕ × ℕ) (long : ◌≡◌ {A = ℕ × ℕ} (p.0, p.1) q) (short : p ≡ Wp q) (arg : g a ≡ b) where
  under-a-projection : G' p.0 (g a) ≡ G' q.0 b
  under-a-projection = cc

mod _ (f h : ℕ → ℕ) (k : (ℕ → ℕ) → ℕ) (long : ◌≡◌ {A = ℕ → ℕ} h (λ x. f x)) where
  one-equation-taken-both-ways : f (k h) ≡ h (k (λ x. f x))
  one-equation-taken-both-ways = cc
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "through-a-normal-form",
                "through-the-long-form",
                "with-no-other-way-at-all",
                "under-a-projection",
                "one-equation-taken-both-ways",
            ],
        )
    });
}

#[test]
fn every_other_step_goes_as_it_comes() {
    let src = r#"data Opt (A : Type 0) : Type 0 where
  none : Opt A
  some : A → Opt A

abbrev emp1 : (A : Type 0) → Opt A
emp1 A = none

abbrev emp2 : (A : Type 0) → Opt A
emp2 A = none

the-old-form-holds-the-index : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt A) → B ≡ A → ◌≡◌ {A = Opt A} none ys → len B (emp1 B) ≡ len A ys
the-old-form-holds-the-index len A B ys h p = cc

a-part-that-only-computes : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) → B ≡ A → len B (emp1 B) ≡ len A (emp2 A)
a-part-that-only-computes len A B h = cc

mod _ (f f2 f3 : ℕ → ℕ) (k m : (ℕ → ℕ) → ℕ) (e1 : ◌≡◌ {A = ℕ → ℕ} f (λ x. f2 x)) (e3 : f2 ≡ f3) (a2 : k (λ x. f2 x) ≡ m f2) where
  an-equation-leaves-a-lambda-at-a-head : f (k f) ≡ f3 (m f3)
  an-equation-leaves-a-lambda-at-a-head = cc

mod _ (G : ℕ → ℕ → ℕ) (x y z : ℕ) (p : ℕ × ℕ) (k m : ℕ × ℕ → ℕ) (r : ℕ → ℕ) (e1 : ◌≡◌ {A = ℕ × ℕ} p (x, y)) (e3 : x ≡ z) (a2 : k (x, y) ≡ r x) where
  an-equation-leaves-a-pair-under-a-projection : G p.0 (k p) ≡ G z (r z)
  an-equation-leaves-a-pair-under-a-projection = cc

abbrev c1 : (A : Type 0) → Opt A
c1 A = none

abbrev c2 : (A : Type 0) → Opt A
c2 A = c1 A

abbrev w1 : (X : Type 0) → Opt X → Opt X
w1 X o = o

abbrev w2 : (X : Type 0) → Opt X → Opt X
w2 X o = w1 X o

mod _ (len : (X : Type 0) → Opt X → ℕ) (p q : Type 0 × ℕ) (long : ◌≡◌ {A = Type 0 × ℕ} (p.0, p.1) q) where
  the-heads-later-rounds-keep-their-turns : len p.0 (c2 p.0) ≡ len q.0 none
  the-heads-later-rounds-keep-their-turns = cc

mod _ (H L : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt B) (h : B ≡ A) (long : ◌≡◌ {A = Opt B → ℕ} (λ o. H B o) (L B)) (q : ys ≡ none) where
  and-the-other-orders-are-still-tried : H B (w2 B ys) ≡ L A none
  and-the-other-orders-are-still-tried = cc
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "the-old-form-holds-the-index",
                "a-part-that-only-computes",
                "an-equation-leaves-a-lambda-at-a-head",
                "an-equation-leaves-a-pair-under-a-projection",
                "the-heads-later-rounds-keep-their-turns",
                "and-the-other-orders-are-still-tried",
            ],
        )
    });
}

/// A level that an entry leaves to be inferred does not keep a constructor's application in the entry apart from the same term in the goal.
/// Here the entry IS the goal.
#[test]
fn a_level_that_an_entry_leaves_to_be_inferred() {
    let src = r#"data Opt {ℓ} (A : Type ℓ) : Type ℓ where
  none : Opt A
  some : A → Opt A

wrap {ℓ} : {A : Type ℓ} → A → Opt A
wrap x = some x

wrap-eq {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
unfolding wrap
wrap-eq x = refl

left-to-be-inferred {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
left-to-be-inferred x = cc ((wrap-eq x))

written {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
written x = cc ((wrap-eq {ℓ} x))
"#;
    with(src, |c| admitted(c, &["left-to-be-inferred", "written"]));
}

#[test]
fn a_term_written_anew_is_seen_by_the_kernel_before_it_is_evaluated() {
    let src = "\
data U : Type 0 where
  u0 : U
  u1 : U

data B : Type 0 where
  tt : B
  ff : B

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fam2 : B → Type 0
Fam2 tt = U
Fam2 ff = B

abbrev sel : (b : B) → Fam2 b → B
sel tt u0 = tt
sel tt u1 = ff
sel ff tt = tt
sel ff ff = ff

abbrev sel2 : (b : B) (z : B) → Fam2 b → B
sel2 b tt x = sel b x
sel2 b ff x = sel b x

axiom kk : B → B

abbrev fd : (b : B) → Fam2 b
fd tt = u0
fd ff = ff

data Bk : B → Type 0 where
  mk : (b : B) → Bk b

abbrev hk : (b : B) → Bk b → B
hk tt _ = tt
hk ff _ = ff

control : (z : B) (r : z ≡ tt) (q : ff ≡ tt) → kk (sel2 tt z u0) ≡ kk ff
control z r q = cc (r, q)

ill-typed : (z : B) (r : z ≡ ff) (q : tt ≡ ff) → kk (sel2 tt z u0) ≡ kk ff
ill-typed z r q = cc (r, q)

together : (z : B) (r : z ≡ tt) → kk (sel z (fd z)) ≡ kk tt
together z r = cc r

together-too : (z : B) (r : z ≡ ff) → kk (sel z (fd z)) ≡ kk ff
together-too z r = cc r

a-constructor : (z : B) (r : z ≡ tt) → kk (hk z (mk z)) ≡ kk tt
a-constructor z r = cc r

axiom kw : B → B
axiom lem : {x : B} → kw x ≡ x

reached-before-what-holds-it : (z : B) (r : z ≡ tt) → kk (hk z (mk z)) ≡ kk (kw tt)
reached-before-what-holds-it z r = cc (r, lem)
";
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        admitted(
            &c,
            &["control", "together", "together-too", "a-constructor"],
        );
        admitted(&c, &["ill-typed"]);
    });
}

/// A field of a `let` is written from the `let`'s variable. Its value, here a proof that names the one before it twice, was written out as a tree. So too in a clause that matches
/// and beside a blank that is still open; an `unfold … in` takes the `let` along.
#[test]
fn a_field_of_a_let_is_written_from_its_variable() {
    let lets: String = (1..=24)
        .map(|k| format!("  let p{k} = both a b p{0}.0 p{0}.1 in\n", k - 1))
        .collect();
    let tower = |last: &str| format!("  let p0 : (a ≡ b) × (a ≡ b) = (e, e) in\n{lets}  {last}\n");
    let src = format!(
        "both : (a b : ℕ) → a ≡ b → a ≡ b → (a ≡ b) × (a ≡ b)
both a b p q = (p, q)

unfoldable same : ℕ → ℕ
same n = n

pick : {{n : ℕ}} → (P : Type 0) → P → n ≡ zero → P
pick P p e = p

plain : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
plain f a b c two e =
{0}
matching : (f : ℕ → ℕ) (a b c n : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
matching f a b c zero two e =
{0}matching f a b c (suc n) two e =
{0}
lifted : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f (same a) ≡ f c
lifted f a b c two e =
{1}
open_blank : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
open_blank f a b c two e =
{2}",
        tower("let q = two p24.0 in cc"),
        "  let q = two e in unfold same in cc\n",
        tower("let q = two p24.0 in pick (f a ≡ f c) (cc) refl"),
    );
    with(&src, |c| {
        let names = ["plain", "matching", "lifted", "open_blank"];
        admitted(c, &names);
        for d in c.decls.iter().filter(|d| names.contains(&&*d.name)) {
            assert!(d.steps.elaboration < 200_000, "{}: {:?}", d.name, d.steps);
        }
    });
}

/// `cc` takes the fields of the hypotheses that are records for equations, in a late attempt. (A text of Rattle's borrow checker, cut loose from the
/// libraries: an arm of a match is given that the matched value is the constructor at the variant's values, as a field of a record of what is at hand.)
#[test]
fn the_fields_of_a_hypothesis_are_equations_too() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Got : Type 0 where
  Nothing : Got
  Pair : ℕ → ℕ → Got

abbrev weighOf : Got → ℕ
weighOf Nothing = zero
weighOf (Pair n c) = n

a-hypothesis : (g : Got) (v : ℕ × ℕ) → g ≡ Pair v.0 v.1 → v.0 ≡ weighOf g
a-hypothesis g v e = cc

in-a-pair : (g : Got) (k : (v : ℕ × ℕ) × (g ≡ Pair v.0 v.1)) → k.0.0 ≡ weighOf g
in-a-pair g k = cc

record Args : Type 0 where
  g : Got

record Known : Type 0 where
  before : Args
  given : (v : ℕ × ℕ) × (before.g ≡ Pair v.0 v.1)

in-a-record : (c : Known) → c.given.0.0 ≡ weighOf c.before.g
in-a-record c = cc

record Start : Type 0 where
  args : Args

record AtArm : Type 0 where
  start : Start

mod _ (before· : AtArm) where
  record Known·own : Type 0 where
    given : (v : ℕ × (ℕ × ℕ)) × (before·.start.args.g ≡ Pair v.0 v.1.0)

record Deep : Type 0 where
  before : AtArm
  known : Known·own before

as-generated : (c : Deep) → c.known.given.0.0 ≡ weighOf c.before.start.args.g
as-generated c = cc

axiom fa : ℕ → ℕ
axiom ga : ℕ → ℕ
axiom qa : (n : ℕ) → fa n ≡ ga n

bound-by-a-let : fa zero ≡ ga zero
bound-by-a-let = let k : ℕ × (fa zero ≡ ga zero) = (zero, λ i. qa zero i) in cc

to-no-avail : (g : Got) (k : (v : ℕ × ℕ) × (g ≡ Pair v.0 v.1)) → k.0.1 ≡ weighOf g
to-no-avail g k = cc
";
    antt_terms::with_large_stack(move |_| {
        let c = &check_file(src, antt_terms::StackBudget::UNLIMITED);
        // (the last: the field is a λ, of which the kernel infers no type)
        admitted(
            c,
            &["a-hypothesis", "in-a-pair", "in-a-record", "bound-by-a-let"],
        );
        // (the asker's own shape: three deep, in a record that takes a parameter)
        admitted(c, &["as-generated"]);
        let d = (c.decls.iter().find(|d| d.name == "to-no-avail")).expect("a report");
        let kinds: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        assert_eq!(
            (d.status, &kinds[..]),
            (Status::Rejected, &[EK::NoProofFound][..])
        );
    });
}

/// What the tests of the laws of constructors declare.
const ENUMS: &str = r#"data E : Type 0 where
  P : ℕ → E
  Q : E
  R : ℕ → E → ℕ → E

data List {ℓ} (A : Type ℓ) : Type ℓ where
  nil : List A
  cons : A → List A → List A

"#;

fn refused(c: &Checked, names: &[&str]) {
