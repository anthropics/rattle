// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `↔` steps of `simp` (spec §4.13, "`↔` steps"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{BASE}{src}");
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n))
        .unwrap_or_else(|| panic!("no report for {n}: {:?}", c.stopped));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

/// Each of `names` is admitted.
fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (status, _, said) = verdict(c, n);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
    }
}

/// All that is said of declaration `n`: its errors, then its notes.
fn said_of(c: &Checked, n: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == n).expect("declared");
    let errors = d.errors.iter().map(|e| e.message.to_string());
    let all = errors.chain(d.notes.iter().map(|it| it.1.clone()));
    Vec::from_iter(all).join("\n")
}

const BASE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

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

infix 1 ◌↔◌
abbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A ↔ B = (A → B) × (B → A)

abbrev ↔-refl {ℓ} : {A : Type ℓ} → A ↔ A
↔-refl = (λ a. a, λ a. a)

"#;

#[test]
fn an_iff_is_applied_at_each_kind_of_type_place() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
  the-goal : Q a → P a
  the-goal q = simp e q

  the-other-way : P a → Q a
  the-other-way p = simp (← e) p

  a-hypothesis : P a → Q a
  a-hypothesis p = simp e at p

  -- the instance names the bound variable
  a-codomain : ((n : ℕ) → Q n) → (n : ℕ) → P n
  a-codomain h = simp e h

  a-domain : (Q a → R) → P a → R
  a-domain h = simp e h

  both : (Q a → Q b) → P a → P b
  both h = simp e h

  both-forth : (P a → P b) → Q a → Q b
  both-forth h = simp e at h

  a-negation : ¬ Q a → ¬ P a
  a-negation h = simp e h

  fields : Q a × R × Q b → P a × R × P b
  fields h = simp e h

  fields-forth : P a × R × P b → Q a × R × Q b
  fields-forth h = simp e at h

  -- each side of the goal stands at a domain and at a codomain
  a-side : P a ↔ Q a
  a-side = simp e ↔-refl

  under-a-field : (n : ℕ) × Q n → (n : ℕ) × P n
  under-a-field h = simp e h

  under-a-field-forth : (n : ℕ) × R × P n → (n : ℕ) × R × Q n
  under-a-field-forth h = simp e at h

  deep : ((n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)) → (n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)
  deep h = simp e h

  deep-forth : ((n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)) → (n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)
  deep-forth h = simp e at h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "the-goal",
                "the-other-way",
                "a-hypothesis",
                "a-codomain",
                "a-domain",
                "both",
                "both-forth",
                "a-negation",
                "fields",
                "fields-forth",
                "a-side",
                "under-a-field",
                "under-a-field-forth",
                "deep",
                "deep-forth",
            ],
        );
    });
}

/// No path lies between two types at two levels. The goal that is left stands at another level than the goal.
#[test]
fn the_two_sides_may_stand_at_two_levels() {
    let src = r#"up : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → Q n) → (n : ℕ) → P n
up P Q e h = simp e h

down : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → P n) → (n : ℕ) → Q n
down P Q e h = simp e at h

-- a declared lemma by its bare name: its level parameter is found anew for each instance
data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Wrap A

abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
unwrap (wrap a) = a

wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
wrap-iff A = (unwrap, wrap)

declared : (A : Type 0) (B : Type 1) → A × B → Wrap A × Wrap (Wrap B)
declared A B h = simp wrap-iff h
"#;
    with(src, |c| {
        admitted(c, &["up", "down", "wrap-iff", "declared"])
    });
}

#[test]
fn iff_steps_and_path_steps_take_turns() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  -- the path first: `P (a + zero)` is `P a` before `e` fits... and `e` fits it as it is too
  path-then-iff : Q a → P (a + zero)
  path-then-iff q = simp (+-zero, e) q

  -- the `↔` first: only what it leaves holds `_ + zero`
  iff-then-path : (f : (n : ℕ) → P n ↔ Q (n + zero)) → Q a → P a
  iff-then-path f q = simp (f, +-zero) q
"#;
    with(src, |c| admitted(c, &["path-then-iff", "iff-then-path"]));
}

/// A side may be a path type: the goal of most proofs is one.
#[test]
fn a_side_may_be_a_path_type() {
    let src = r#"abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

suc-inj-iff : (m n : ℕ) → (suc m ≡ suc n) ↔ (m ≡ n)
suc-inj-iff m n = (λ p. ap pred p, λ p. ap suc p)

one : (m n : ℕ) → m ≡ n → suc m ≡ suc n
one m n h = simp suc-inj-iff h

three : (m n : ℕ) → m ≡ n → suc (suc (suc m)) ≡ suc (suc (suc n))
three m n h = simp suc-inj-iff h

forth : (m n : ℕ) → suc (suc m) ≡ suc (suc n) → m ≡ n
forth m n h = simp suc-inj-iff at h
"#;
    with(src, |c| admitted(c, &["one", "three", "forth"]));
}

#[test]
fn side_conditions_are_proved_as_for_a_path() {
    let src = r#"mod _ (P Q Pos : ℕ → Type 0) (c : (n : ℕ) → Pos n → (P n ↔ Q n)) (a : ℕ) where
  listed : Pos a → Q a → P a
  listed p q = simp (c, p) q

  a-hypothesis : Pos a → Q a → P a
  a-hypothesis p q = simp c q

  -- the variable that the walk has gone under proves it
  bound-in-the-goal : (Pos a → Q a) → Pos a → P a
  bound-in-the-goal h = simp c h

  unproved : Q a → P a
  unproved q = simp c q

  -- the domain is rewritten too, and the proof of the side condition is the variable at the domain AS IT STOOD
  mod _ (Neg : ℕ → Type 0) (d : (n : ℕ) → Pos n ↔ Neg n) where
    back : (Neg a → Q a) → Pos a → P a
    back h = simp (c, d) h

    forth : (Pos a → P a) → Neg a → Q a
    forth h = simp (c, d) at h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "listed",
                "a-hypothesis",
                "bound-in-the-goal",
                "back",
                "forth",
            ],
        );
        let (status, kind, said) = verdict(c, "unproved");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(said.contains("nothing supplies that argument"), "{said}");
    });
}

/// A call that stands for a function type is tried whole before it is opened. Were its parts tried first, `mem-single` would rewrite
/// inside `Sub (single a) t`, which would then be a call no more, and `single-sub` would never fit.
#[test]
fn a_call_is_tried_before_what_it_stands_for() {
    let src = r#"abbrev Sub : (ℕ → Type 0) → (ℕ → Type 0) → Type 0
Sub s t = (x : ℕ) → s x → t x

abbrev single : ℕ → ℕ → Type 0
single a x = x ≡ a

mod _ (E : ℕ → ℕ → Type 0) (mem-single : (a x : ℕ) → single a x ↔ E x a) (single-sub : (a : ℕ) (t : ℕ → Type 0) → Sub (single a) t ↔ t a) where
  whole : (a : ℕ) (t : ℕ → Type 0) → t a → Sub (single a) t
  whole a t h = simp (mem-single, single-sub) h

  -- with no lemma about the call, it is opened
  opened : (a : ℕ) (t : ℕ → Type 0) → ((x : ℕ) → E x a → t x) → Sub (single a) t
  opened a t h = simp mem-single h
"#;
    with(src, |c| admitted(c, &["whole", "opened"]));
}

/// Where something later mentions the variable or the field, a function cannot be carried through.
#[test]
fn what_something_later_depends_on_is_no_place() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-domain : (D : P a → Type 0) → ((p : P a) → D p) → (p : P a) → D p
  a-domain D h = simp e h

  a-field : (D : P a → Type 0) → (p : P a) × D p → (p : P a) × D p
  a-field D h = simp e h

  -- the last field is one all the same
  the-last : (D : P a → Type 0) → (p : P a) × D p × Q a → (p : P a) × D p × P a
  the-last D h = simp e h

  -- an argument of a family is no type place
  a-family : (F : Type 0 → Type 0) → F (Q a) → F (P a)
  a-family F h = simp e h
"#;
    with(src, |c| {
        for n in ["a-domain", "a-field", "a-family"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(said.contains("is tried at the goal itself"), "{said}");
        }
        admitted(c, &["the-last"]);
    });
}

#[test]
fn what_goes_on_for_ever_is_seen() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-ring : Q a → P a
  a-ring q = simp (e, ← e) q

  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → Q a → P a
  grows g q = simp g q

  grows-in-a-later-field : (g : (n : ℕ) → P n ↔ (Q n × P n)) → Q a → P a
  grows-in-a-later-field g q = simp g q

  grows-in-a-domain : (g : (n : ℕ) → P n ↔ (P n → Q n)) → Q a → P a
  grows-in-a-domain g q = simp g q

-- the other side is the side with its variables permuted: applied only where that makes the type smaller
comm : (R : ℕ → ℕ → Type 0) (s : (m n : ℕ) → R m n ↔ R n m) (a b : ℕ) → R a b ↔ R b a
comm R s a b = simp s ↔-refl
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "a-ring");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("undo one another"), "{said}");
        for n in ["grows", "grows-in-a-later-field", "grows-in-a-domain"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {said}"
            );
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
        }
        admitted(c, &["comm"]);
    });
}

/// It is known by its shape, under whatever name, and a pair of functions that are not converse is none.
#[test]
fn an_iff_is_known_by_its_shape() {
    let src = r#"mod _ (P Q S : ℕ → Type 0) (a : ℕ) where
  written-out : (e : (n : ℕ) → (P n → Q n) × (Q n → P n)) → Q a → P a
  written-out e q = simp e q

  not-converse : (e : (n : ℕ) → (P n → Q n) × (S n → P n)) → Q a → P a
  not-converse e q = simp e q

  three-fields : (e : (n : ℕ) → (P n → Q n) × (Q n → P n) × ℕ) → Q a → P a
  three-fields e q = simp e q
"#;
    with(src, |c| {
        admitted(c, &["written-out"]);
        for n in ["not-converse", "three-fields"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNeedsPath)),
                "{n}: {said}"
            );
        }
    });
}

/// An `↔` lemma still proves a side condition that is an instance of it, as any lemma that ends in no path does; and one that
/// does not unfold here is not refused for that.
#[test]
fn an_iff_lemma_is_a_fact_too() {
    let src = r#"Pz : ℕ → Type 0
Pz n = n ≡ zero

Qz : ℕ → Type 0
Qz n = Pz n × Unit {0}

pq : (n : ℕ) → Pz n ↔ Qz n
unfolding Qz
pq n = (λ p. (p, tt), λ q. q.0)

-- `pq` does not unfold here, and is not listed to be opened
sealed-lemma : (a : ℕ) → Qz a → Pz a
sealed-lemma a q = simp pq q

mod _ (f g : ℕ → ℕ) (c : (n : ℕ) → (Pz n ↔ Qz n) → f n ≡ g n) (a : ℕ) where
  as-a-fact : (W : ℕ → Type 0) → W (g a) → W (f a)
  as-a-fact W h = simp (c, pq) h
"#;
    with(src, |c| {
        admitted(c, &["pq", "sealed-lemma", "as-a-fact"]);
        // (and no note advises to take it out of the list)
        let d = (c.decls.iter().find(|d| d.name == "as-a-fact")).expect("a report");
        assert!(
            !d.notes.iter().any(|(_, m)| m.contains("pq")),
            "{:?}",
            d.notes
        );
    });
}

#[test]
fn the_term_is_made_of_the_lemmas_halves() {
    let src = r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → P a
t P Q e a q = simp e q

-- it computes: the map is the lemma's half applied
computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a q ≡ (e a).1 q
computes P Q e a q = refl
"#;
    with(src, |c| admitted(c, &["t", "computes"]));
}

/// A side that is itself a record type or a function type shows its variables only under that former, which the matcher's
/// first reading does not read: the round with the second reading finds them.
#[test]
fn a_side_that_is_a_former_is_read_by_the_second_reading() {
    let src = r#"and-unit : (A : Type 0) → (A × Unit {0}) ↔ A
and-unit A = (λ p. p.0, λ a. (a, tt))

unit-imp : (A : Type 0) → (Unit {0} → A) ↔ A
unit-imp A = (λ f. f tt, λ a _. a)

clean : (P : ℕ → Type 0) (a : ℕ) → P a → P a × Unit {0}
clean P a p = simp and-unit p

twice : (P : ℕ → Type 0) (a : ℕ) → P a → (P a × Unit {0}) × Unit {0}
twice P a p = simp and-unit p

both : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a × Unit {0}
both P a p = simp (and-unit, unit-imp) p
"#;
    with(src, |c| admitted(c, &["clean", "twice", "both"]));
}

#[test]
fn a_set_may_hold_iff_lemmas() {
    let src = r#"data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Wrap A

abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
unwrap (wrap a) = a

wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
wrap-iff A = (unwrap, wrap)

ruleset Both = (wrap-iff, +-zero)

by-a-set : (P : ℕ → Type 0) (a : ℕ) → P a → Wrap (P (a + zero))
by-a-set P a p = simp Both p

turned : (P : ℕ → Type 0) (a : ℕ) → Wrap (P a) → P a
turned P a w = simp (← (wrap-iff (P a))) w

closed-iff : Wrap (Wrap ℕ) ↔ ℕ
closed-iff = (λ w. unwrap (unwrap w), λ n. wrap (wrap n))

ruleset Closed = (closed-iff, +-zero)

by-the-closed : ℕ → Wrap (Wrap ℕ)
by-the-closed n = simp Closed n

by-the-other : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
by-the-other P a p = simp Closed p
"#;
    with(src, |c| {
        admitted(c, &["by-a-set", "turned", "by-the-closed", "by-the-other"]);
        // (a member counts to its set)
        assert_eq!(
            said_of(c, "by-the-closed") + &said_of(c, "by-the-other"),
            ""
        );
    });
}

/// `simp L at h` states its own type after an `↔` step too.
#[test]
fn on_a_hypothesis_it_synthesizes() {
    let src = r#"under-a-let : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (ℕ → P a) → Q a
under-a-let P Q e a h = let k = simp e at h in k zero
"#;
    with(src, |c| admitted(c, &["under-a-let"]));
}

/// With a bare variable for the side to be found, which everything fits, an `↔` lemma is no equation. The list is not refused for it:
/// the lemma is left what it was before there were `↔` steps.
#[test]
fn with_a_bare_side_it_is_no_equation() {
    let src = r#"abbrev imp-unit : (A : Type 0) → A ↔ (Unit {0} → A)
imp-unit A = (λ a _. a, λ f. f tt)

beside-a-path : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
beside-a-path P a p = simp (+-zero, imp-unit) p

-- the other way its side is no bare variable
turned : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a
turned P a p = simp (← imp-unit) p

alone : (P : ℕ → Type 0) (a : ℕ) → P a → P a
alone P a p = simp imp-unit p
"#;
    with(src, |c| {
        admitted(c, &["beside-a-path", "turned"]);
        let (status, kind, said) = verdict(c, "alone");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
    });
}

/// A line that follows a round of `↔` steps is coerced along at the level of what that round has left.
#[test]
fn a_line_after_a_step_to_another_level() {
    let src = r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (g : ℕ → ℕ) (a b : ℕ) (q : g a ≡ b) where
  up : ((n : ℕ) → P n ↔ Q (g n)) → Q b → P a
  up e h = simp (e, q) h

  down : ((n : ℕ) → Q n ↔ P (g n)) → P b → Q a
  down e h = simp (e, q) h
"#;
    with(src, |c| admitted(c, &["up", "down"]));
}

/// A lemma that fits its own result only as long as two numerals last is not taken to loop.
#[test]
fn a_lemma_that_peels_two_numerals_comes_to_rest() {
    let numeral = |n| (0..n).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let src = format!(
        "abbrev One : Type 0\nOne = Unit\n\nabbrev Below : ℕ → ℕ → Type 0\nBelow m zero = ℕ\nBelow zero (suc n) = One\nBelow (suc m) (suc n) = Below m n\n
step : (m n : ℕ) → Below (suc m) (suc n) ↔ (One → Below m n)\nstep m n = ((λ h _. h), (λ h. h tt))\n
ten : ({}One) → Below ({}) ({})\nten q = simp step q\n",
        "One → ".repeat(10),
        numeral(10),
        numeral(11)
    );
    with(&src, |c| admitted(c, &["ten"]));
}

/// No line of types is coerced along, so nothing is asked of the goal's sort. A Π over the interval is no type place.
#[test]
fn nothing_is_asked_of_the_goals_sort() {
    let src = r#"interval : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
interval P Q e a q = simp e (λ _. q)

with-a-path : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
with-a-path P Q e a q = simp (e, +-zero) (λ _. q)

-- a pretype with a type place
a-domain : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (Q a → (i : 𝕀) → ℕ) → P a → (i : 𝕀) → ℕ
a-domain P Q e a h = simp e h
"#;
    with(src, |c| {
        admitted(c, &["a-domain"]);
        let (status, kind, said) = verdict(c, "interval");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        let (status, kind, said) = verdict(c, "with-a-path");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteIntoPretype)),
            "{said}"
        );
    });
}

/// Congruences for the truncation, `Dec` and a sum, each at levels of its own; and a disjunction that stands for a truncated sum.
const CONGRUENCES: &str = r#"trunc {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
trunc e = (∥∥₁_rec squash₁ (λ x. ∣ e.0 x ∣₁), ∥∥₁_rec squash₁ (λ y. ∣ e.1 y ∣₁))

dec {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (Dec X ↔ Dec Y)
dec e = (elim [ yes x ↦ yes (e.0 x) | no n ↦ no (λ y. n (e.1 y)) ], elim [ yes y ↦ yes (e.1 y) | no n ↦ no (λ x. n (e.0 x)) ])

infixr 2 ◌⊎◌ ◌∨₁◌
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

sum {ℓ ℓ' κ κ'} : {X : Type ℓ} {Y : Type ℓ'} {Z : Type κ} {W : Type κ'} → (X ↔ Y) → (Z ↔ W) → ((X ⊎ Z) ↔ (Y ⊎ W))
sum e f = (elim [ inl x ↦ inl (e.0 x) | inr z ↦ inr (f.0 z) ], elim [ inl y ↦ inl (e.1 y) | inr w ↦ inr (f.1 w) ])

abbrev ◌∨₁◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A ∨₁ B = ∥ A ⊎ B ∥₁

"#;

/// Through a former that is neither `→` nor `×` a function is carried by a congruence of the list: what stands for its `X` is a type
/// place.
#[test]
fn a_listed_congruence_leads_through_another_former() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
  truncated : ∥ Q a ∥₁ → ∥ P a ∥₁
  truncated h = simp (e, trunc) h

  forth : ∥ P a ∥₁ → ∥ Q a ∥₁
  forth h = simp (e, trunc) at h

  -- the instance names the variable that the record type binds
  exists : ∥ ((n : ℕ) × R × Q n) ∥₁ → ∥ ((n : ℕ) × R × P n) ∥₁
  exists h = simp (e, trunc) h

  decided : Dec (Q a) → Dec (P a)
  decided h = simp (e, dec) h

  -- where nothing is rewritten under a hypothesis, its two sides are one
  one-summand : R ⊎ Q a → R ⊎ P a
  one-summand h = simp (e, sum) h

  both-summands : Q a ⊎ Q b → P a ⊎ P b
  both-summands h = simp (e, sum) h

  -- one congruence beneath another, through a call that stands for the two formers
  or : Q a ∨₁ (R ∨₁ Q b) → P a ∨₁ (R ∨₁ P b)
  or h = simp (e, trunc, sum) h

  or-forth : P a ∨₁ (R ∨₁ P b) → Q a ∨₁ (R ∨₁ Q b)
  or-forth h = simp (e, trunc, sum) at h

  -- beneath and above what needs no lemma
  between : ((n : ℕ) → ¬ ∥ (Q n → R) × Dec (Q a) ∥₁) → (n : ℕ) → ¬ ∥ (P n → R) × Dec (P a) ∥₁
  between h = simp (e, trunc, dec) h

  a-side : ∥ P a ∥₁ ↔ ∥ Q a ∥₁
  a-side = simp (e, trunc) ↔-refl

  -- turned round, it is the same congruence
  turned : ∥ Q a ∥₁ → ∥ P a ∥₁
  turned h = simp (e, ← trunc) h

  -- a hypothesis of the context is a congruence too
  local : (F : Type 0 → Type 0) (c : (X Y : Type 0) → (X ↔ Y) → (F X ↔ F Y)) → F (Q a) → F (P a)
  local F c h = simp (e, c) h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "truncated",
                "forth",
                "exists",
                "decided",
                "one-summand",
                "both-summands",
                "or",
                "or-forth",
                "between",
                "a-side",
                "turned",
                "local",
            ],
        );
    });
}

/// What a place becomes may stand at another level than the place: the congruence's level for it is read off what it has become.
#[test]
fn a_congruence_is_taken_at_the_level_of_what_is_left() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  up : ∥ Q a ∥₁ → ∥ P a ∥₁
  up h = simp (e, trunc) h

  down : ∥ P a ∥₁ → ∥ Q a ∥₁
  down h = simp (← e, trunc) h

  -- this one has a single level for both sides
  level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  level = trunc

  at-one-level : ∥ Q a ∥₁ → ∥ P a ∥₁
  at-one-level h = simp (e, level) h
"#
    );
    with(&src, |c| {
        admitted(c, &["up", "down"]);
        let (status, kind, said) = verdict(c, "at-one-level");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// A congruence rewrites nothing by itself, and leads nowhere where the list has no equation for what stands beneath it. Without it
/// the place is not reached, and the refusal says what is missing.
#[test]
fn a_congruence_alone_rewrites_nothing() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
  alone : ∥ P a ∥₁ → ∥ P a ∥₁
  alone h = simp trunc h

  nothing-beneath : ∥ R ∥₁ → ∥ R ∥₁
  nothing-beneath h = simp (e, trunc) h

  not-listed : ∥ Q a ∥₁ → ∥ P a ∥₁
  not-listed h = simp e h

  the-wrong-one : ∥ Q a ∥₁ → ∥ P a ∥₁
  the-wrong-one h = simp (e, dec) h
"#
    );
    with(&src, |c| {
        for n in ["alone", "nothing-beneath", "not-listed", "the-wrong-one"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(
                said.contains("only if the list holds a congruence"),
                "{n}: {said}"
            );
        }
    });
}

/// A hypothesis `X ↔ Y` both of whose sides the side to be found shows leads nowhere: it is a side condition like any other, and the
/// lemma is an equation, as it was before there were congruences.
#[test]
fn a_hypothesis_with_both_sides_shown_is_a_side_condition() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (a : ℕ) (F G : Type 0 → Type 0 → Type 0) where
  both-shown : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) (pq : P a ↔ Q a) → G (P a) (Q a) → F (P a) (Q a)
  both-shown c pq h = simp (c, pq) h

  not-proved : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) → G (P a) (Q a) → F (P a) (Q a)
  not-proved c h = simp c h
"#;
    with(src, |c| {
        admitted(c, &["both-shown"]);
        let (status, kind, said) = verdict(c, "not-proved");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(
            said.contains("side condition") || said.contains("nothing supplies"),
            "{said}"
        );
    });
}

/// Two hypotheses may share the side that the place does not show. The congruence is applied only if their shown sides become one type.
#[test]
fn two_hypotheses_that_share_a_side() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a b : ℕ) (c : (X Z Y : Type 0) → (X ↔ Y) → (Z ↔ Y) → ((X ⊎ Z) ↔ (Y ⊎ Y))) where
  one-type : Q a ⊎ Q a → P a ⊎ P a
  one-type h = simp (e, c) h

  two-types : Q a ⊎ Q a → P a ⊎ P b
  two-types h = simp (e, c) h
"#
    );
    with(&src, |c| {
        admitted(c, &["one-type"]);
        let (status, kind, said) = verdict(c, "two-types");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// A side that computes to a bare variable fits every place, and what stands for the variable is the place again: such a lemma leads
/// nowhere.
#[test]
fn a_side_that_computes_to_a_variable_leads_nowhere() {
    let src = r#"abbrev Same : Type 0 → Type 0
Same X = X

mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (c : (X Y : Type 0) → (X ↔ Y) → (Same X ↔ Same Y)) where
  same : ∥ Q a ∥₁ → ∥ P a ∥₁
  same h = simp (e, c) h
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "same");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// The congruence's other side may mention the hypothesis, and so the proof of a side condition that was used beneath it. If that
/// is a variable which the goal binds, the variable's domain is no type place.
#[test]
fn what_a_congruence_leaves_may_show_a_bound_variable() {
    let src = r#"mod _ (P Q : Type 0) (R R' : Type 0) (p : P) (s : R → (P ↔ Q)) (t : R ↔ R') (c : (X Y : Type 0) (x : X) → (h : X ↔ Y) → ((x ≡ x) ↔ (h.0 x ≡ h.0 x))) where
  shown : ((v : R) → ((s v).0 p ≡ (s v).0 p)) → (v : R) → (p ≡ p)
  shown h = simp (s, t, c) h
"#;
    with(src, |c| admitted(c, &["shown"]));
}

/// A congruence that does not take what its part has become is passed over, and the next one of the list is tried, wherever it stands.
#[test]
fn the_next_congruence_is_tried() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  low : {X Y : Type 0} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  low = trunc

  after-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  after-it h = simp (e, trunc, low) h

  before-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  before-it h = simp (e, low, trunc) h

  nested : ∥ ∥ ∥ Q a ∥₁ ∥₁ ∥₁ → ∥ ∥ ∥ P a ∥₁ ∥₁ ∥₁
  nested h = simp (e, low, trunc) h
"#
    );
    with(&src, |c| admitted(c, &["after-it", "before-it", "nested"]));
}

/// Several congruences for one former do not walk again what the first has walked in vain. (Four of them over ten levels would make
/// 4¹⁰ walks.)
#[test]
fn what_was_walked_in_vain_is_not_walked_again() {
    let deep = |t: &str| format!("{}{t}{}", "∥ ".repeat(10), " ∥₁".repeat(10));
    let src = format!(
        "{CONGRUENCES}{}",
        r#"t1 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t1 = trunc

t2 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t2 = trunc

t3 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t3 = trunc

by-a-path : (R R' : Type 0) (p : R ≡ R') → DEEP-R' → DEEP-R
by-a-path R R' p h = simp (p, trunc, t1, t2, t3) h
"#
        .replace("DEEP-R'", &deep("R'"))
        .replace("DEEP-R", &deep("R"))
    );
    with(&src, |c| admitted(c, &["by-a-path"]));
}

/// Congruences that stand right beneath one another double nothing: the inner instance is the outer hypothesis's proof. (A chain of
/// seventeen disjuncts is 32 congruences deep. With both functions written out at each, the term would have 2³² parts.)
#[test]
fn congruences_right_beneath_one_another_double_nothing() {
    let chain = |t: &str| format!("{}{t}", "R ∨₁ ".repeat(16));
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
  back : CHAIN-Q → CHAIN-P
  back h = simp (e, trunc, sum) h

  forth : CHAIN-P → CHAIN-Q
  forth h = simp (e, trunc, sum) at h

  turned : CHAIN-P → CHAIN-Q
  turned h = simp (← e, ← trunc, ← sum) h
"#
        .replace("CHAIN-Q", &chain("Q a"))
        .replace("CHAIN-P", &chain("P a"))
    );
    with(&src, |c| admitted(c, &["back", "forth", "turned"]));
}

/// A listed congruence that is not applied is named in the refusal, with the reason.
#[test]
fn a_congruence_that_is_not_applied_is_told() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (P' : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (e' : (n : ℕ) → P n ↔ P' n) (a : ℕ) where
  one-level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  one-level = trunc

  level-moves : ∥ Q a ∥₁ → ∥ P a ∥₁
  level-moves h = simp (e, one-level) h

  decided : {X Y : Type 0} → Dec X → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  decided _ = trunc

  a-condition : (d : Dec (P a)) → ∥ P' a ∥₁ → ∥ P a ∥₁
  a-condition d h = simp (e', decided, d) h
"#
    );
    with(&src, |c| {
        for (n, words) in [
            (
                "level-moves",
                "applied to what that part becomes is ill typed",
            ),
            ("a-condition", "proves no side condition for a congruence"),
        ] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(said.contains(words), "{n}: {said}");
        }
    });
}

/// The term is the congruence at the two functions, so it computes as the congruence does.
#[test]
fn the_term_is_the_congruence_at_the_two_functions() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Dec (Q a) → Dec (P a)
unfolding dec
t P Q e a h = simp (e, dec) h

computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a (yes q) ≡ yes ((e a).1 q)
unfolding dec
computes P Q e a q = refl
"#
    );
    with(&src, |c| admitted(c, &["t", "computes"]));
}

/// A loop beneath a congruence is seen as it is elsewhere.
#[test]
fn what_goes_on_for_ever_beneath_a_congruence_is_seen() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-ring : ∥ Q a ∥₁ → ∥ P a ∥₁
  a-ring q = simp (e, ← e, trunc) q

  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows g q = simp (g, trunc) q

  grows-beneath-itself : (g : (n : ℕ) → P n ↔ ∥ P n ∥₁) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows-beneath-itself g q = simp (g, trunc) q
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "a-ring");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("undo one another"), "{said}");
        for n in ["grows", "grows-beneath-itself"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {said}"
            );
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
        }
    });
}

/// The laws by which `Unit` leaves a pair or a function type, each at levels of its own: ordinary lemmas.
const UNIT_LAWS: &str = r#"true-and {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} × X) ↔ X
true-and = (λ p. p.1, λ x. (tt, x))

and-true {ℓ ℓ'} : {X : Type ℓ} → (X × Unit {ℓ'}) ↔ X
and-true = (λ p. p.0, λ x. (x, tt))

imp-true {ℓ ℓ'} : {X : Type ℓ} → (X → Unit {ℓ'}) ↔ Unit {ℓ'}
imp-true = (λ _. tt, λ _ _. tt)

true-imp {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} → X) ↔ X
true-imp = (λ f. f tt, λ x _. x)

"#;

/// A level parameter of a lemma may stand only under a binder of its side, or in the type of what stands there for an argument. The
/// second reading of the place finds it.
#[test]
fn a_level_is_found_under_a_binder_of_the_side() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P : ℕ → Type 0) (B : Type 1) (a : ℕ) where
  first : P a → Unit {0} × P a
  first h = simp true-and h

  last : P a → P a × Unit {0}
  last h = simp and-true h

  codomain : P a → Unit {0}
  codomain = simp imp-true tt

  domain : P a → Unit {0} → P a
  domain h = simp true-imp h

  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → Unit {0} × P n
  under-a-binder h = simp true-and h

  twice : Unit {0} → (n : ℕ) → P n → Unit {0}
  twice h = simp imp-true h

  higher : B → Unit {2} × B
  higher h = simp true-and h

  forth : Unit {0} × P a → P a
  forth h = simp true-and at h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "first",
                "last",
                "codomain",
                "domain",
                "under-a-binder",
                "twice",
                "higher",
                "forth",
            ],
        );
    });
}

/// A lemma whose levels the second reading has found, and which does not fit after all, is not said to want its levels written.
#[test]
fn a_level_that_was_found_is_not_asked_for() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"no-unit : (R S : Type 0) → S → S × R
no-unit R S h = simp and-true h
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "no-unit");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(!said.contains("write its level arguments"), "{said}");
    });
}

/// In a list that holds an `↔` equation, a fact is one too: what it proves is equivalent to `Unit`.
#[test]
fn a_fact_is_an_equation_with_unit() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (W : ℕ → ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (w : (m n : ℕ) → U m → W m n) where
  a-field : P a → U a × P a
  a-field h = simp (u, true-and) h

  forth : U a × P a → P a
  forth h = simp (u, true-and) at h

  -- the proof names the variable that the goal binds
  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → P n × U n
  under-a-binder h = simp (u, and-true) h

  a-domain : R → U a → R
  a-domain h = simp (u, true-imp) h

  the-goal : (n : ℕ) → R → U n
  the-goal = simp (u, imp-true) tt

  -- its own premise is a side condition, which the other fact proves
  conditional : P a → W a a × P a
  conditional h = simp (u, w, true-and) h

  -- a hypothesis is not rewritten by the fact that it is itself
  itself : (e : (n : ℕ) → U n ↔ P n) → (n : ℕ) → P n
  itself e = simp (u, e) at u

  -- without a law that takes `Unit` away it stays
  stays : Unit {0} × P a → U a × P a
  stays h = simp (u, true-imp) h

  -- at the level of what the fact proves
  higher : (B : ℕ → Type 2) (b : (n : ℕ) → B n) → Unit {2} × P a → B a × P a
  higher B b h = simp (b, true-imp) h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "a-field",
                "forth",
                "under-a-binder",
                "a-domain",
                "the-goal",
                "conditional",
                "itself",
                "stays",
                "higher",
            ],
        );
    });
}

/// Where its no would stand, a call with no last argument closes a goal that holds as it stands, and takes the one element of what is left.
#[test]
fn a_closing_call_takes_at_last_what_holds_as_it_stands() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (R : Type 0) (f : ℕ → ℕ) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → f (suc n) ≡ n) where
  by-refl : zero + f a ≡ f a
  by-refl = simp e

  at-a-blank : zero + f a ≡ f a
  at-a-blank = simp (e _)

  unit : (n : ℕ) → R → U n
  unit = simp (u, imp-true)

  under-a-binder : (n : ℕ) → U n × U a
  under-a-binder = simp (u, true-imp)

  one : Unit {0} × (R → Unit {0})
  one = simp e

  last-in-a-row : zero + f a ≡ f a
  last-in-a-row = first_of (rw e, simp e)

  followed : zero + f a ≡ f a
  followed = first_of (simp e, assumption)

  with-a-term : zero + f a ≡ f a
  with-a-term = simp e refl

  a-hypothesis : zero + f a ≡ f a → zero + f a ≡ f a
  a-hypothesis h = simp e at h

  apart : f a ≡ a
  apart = simp e

  more-is-left : U a × P a
  more-is-left = simp (u, true-imp)

  by-rw : R ≡ Unit {0} → R
  by-rw q = rw q
"#
    );
    with(&src, |c| {
        let by_refl = "used no entry of its list: `refl` proves this goal as it stands";
        for (n, note) in [
            ("by-refl", by_refl),
            ("at-a-blank", by_refl),
            ("unit", ""),
            ("under-a-binder", "never applied `true-imp`"),
            ("one", "used no entry of its list: this goal has just one"),
            ("last-in-a-row", by_refl),
            ("followed", by_refl),
        ] {
            admitted(c, &[n]);
            let said = said_of(c, n);
            let told = said.contains(note) && said.is_empty() == note.is_empty();
            assert!(told, "{n}: {said}");
        }
        for (n, kind, refl) in [
            ("with-a-term", EK::RewriteNoOccurrence, true),
            ("a-hypothesis", EK::RewriteNoOccurrence, false),
            ("apart", EK::RewriteNoOccurrence, false),
            ("more-is-left", EK::NoProofFound, false),
            ("by-rw", EK::NoProofFound, false),
        ] {
            let said = said_of(c, n);
            assert_eq!(verdict(c, n).1, Some(kind), "{n}: {said}");
            assert_eq!(said.contains("`refl` proves"), refl, "{n}: {said}");
        }
    });
}

/// Where two instances fit, the constant path does not take the place of the refusal.
#[test]
fn a_closing_call_passes_over_no_ambiguity() {
    let src = r#"data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]

record K : Type 0 where
  p : base ≡ base

abbrev turn : (A : Type 0) → ⦃c : K⦄ → (base ≡ base) ↔ (zero ≡ zero)
turn A ⦃c = c⦄ = (λ _. refl, λ _. c.p)

instance abbrev k1 : K
k1 = record { p = λ i. loop i }

abbrev one : base ≡ base
one = simp (turn K)

instance abbrev k2 : K
k2 = record { p = λ i. hcom 0 1 base [ i = 0 ↦ j. loop j | i = 1 ↦ j. base ] }

two : base ≡ base
two = simp (turn K)

is-the-loop : one ≡ (λ i. loop i)
is-the-loop = refl

-- the side names the instance
record M : Type 0 where
  a : S
  l : a ≡ a

abbrev by-the-side : ⦃m : M⦄ → (m.a ≡ m.a) ↔ (zero ≡ zero)
by-the-side ⦃m = m⦄ = (λ _. refl, λ _. m.l)

instance abbrev m1 : M
m1 = record { a = base; l = k1.p }

instance abbrev m2 : M
m2 = record { a = base; l = k2.p }

in-the-match : base ≡ base
in-the-match = simp by-the-side

-- a side condition asks for it
data D : Type 0 where
  d : (base ≡ base) → D

abbrev of-k : ⦃k : K⦄ → D
of-k ⦃k = k⦄ = d k.p

abbrev by-d : D → (base ≡ base) ↔ (zero ≡ zero)
by-d (d q) = (λ _. refl, λ _. q)

below : base ≡ base
below = simp (by-d, of-k)

-- the look-up is not made under a dimension that its type names
record E (n : ℕ) : Type 0 where
  e : ℕ

instance all : {n : ℕ} → E n
all = record { e = zero }

abbrev at : ℕ → S
at n = base

abbrev round : (n : ℕ) ⦃x : E n⦄ → at n ≡ base
round n = λ i. loop i

-- nothing fits, and the path may be a loop
idle : (f : ℕ → S) → ((n : ℕ) → f n ≡ base) → base ≡ base
idle f e = simp e

-- a truncation is no such type
data Q : Type 0 where
  mk : ℕ → Q
  eq : (n : ℕ) (i : 𝕀) → Q [ i = 0 ↦ mk n | i = 1 ↦ mk zero ]
  hub : (S → Q) → Q
  spoke : (s : S) (f : S → Q) (i : 𝕀) → Q [ i = 0 ↦ hub f | i = 1 ↦ f s ]

truncated : (f : ℕ → Q) → ((n : ℕ) → f n ≡ mk n) → mk zero ≡ mk (zero + zero)
truncated f e = simp e

not-made : (p : zero ≡ zero) → Path ((i : 𝕀) → S [ ]) (λ i. at (p i)) (λ i. base)
not-made p = simp round
"#;
    with(src, |c| {
        admitted(c, &["one", "is-the-loop", "truncated"]);
        for n in ["two", "in-the-match", "below", "idle", "not-made"] {
            assert_eq!(verdict(c, n).1, Some(EK::RewriteNoOccurrence), "{n}");
        }
    });
}

/// Nor where a count has ended the rounds of a side condition.
#[test]
fn a_closing_call_takes_no_value_by_a_count() {
    let mut src = String::from(
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\nrecord B : Type 0 where\n  it : S\n\n\
         abbrev b : B\nb = record { it = base }\n\n",
    );
    for (name, rounds) in [("near", 7), ("far", 8)] {
        let at = format!("{}a{}", "(s ".repeat(rounds), ")".repeat(rounds));
        src += &format!(
            "{name} : (f g s : ℕ → ℕ) (a : ℕ) → ((x : ℕ) → f x ≡ g (f (s x))) → g zero ≡ zero → f {at} ≡ zero\n    \
             → (f a ≡ zero → (b ≡ b) ↔ (zero ≡ zero)) → b ≡ b\n\
             {name} f g s a step gone stop by = simp (by, stop, step, gone)\n\n"
        );
    }
    with(&src, |c| {
        admitted(c, &["near"]);
        assert_eq!(verdict(c, "far").1, Some(EK::RewriteNoOccurrence));
    });
}

/// It builds no record with a field that is private to another module, however deep.
#[test]
fn a_closing_call_writes_no_private_field() {
    let other = "pub record Shut : Type 0 where\n  it : Unit {0}\n\npub record Seen : Type 0 where\n  pub it : Unit {0}\n";
    let mut src = format!("from lib.Other use Shut, Seen\n{BASE}");
    for it in ["Shut", "Seen"] {
        src += &format!(
            "mod _ (P : Type 0) (e : P ↔ {it}) where\n  idle{it} : {it}\n  idle{it} = simp e\n\n  left{it} : P\n  left{it} = simp e\n\n  deep{it} : Unit {{0}} × (ℕ → {it})\n  deep{it} = simp e\n\n"
        );
    }
    antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut files = MemoryModules([("lib.Other".into(), other.into())].into_iter().collect());
        let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
        admitted(&c, &["idleSeen", "leftSeen", "deepSeen"]);
        for n in ["idleShut", "leftShut", "deepShut"] {
            assert_eq!(verdict(&c, n).0, Status::Rejected, "{n}");
        }
    });
}

/// An `↔` entry whose side is a bare variable is no equation, so a fact beside it alone is none either, and the list is refused as it
/// was.
#[test]
fn a_fact_beside_no_equation_is_none() {
    let src = r#"mod _ (U : ℕ → Type 0) (a : ℕ) (u : (n : ℕ) → U n) (same : (X : Type 0) → X ↔ X) where
  bare : Unit {0} → U a
  bare h = simp (same, u) h
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "bare");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("is a bare variable"), "{said}");
    });
}

/// `rw` names the `↔` entry that it cannot rewrite by, and does not ask to unfold it.
#[test]
fn rw_names_the_iff_that_it_cannot_use() {
    let src = r#"shut : (P : ℕ → Type 0) (n : ℕ) → P n ↔ P (zero + n)
shut P n = ↔-refl

mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) where
  alone : Q a → P a
  alone q = rw e q

  alone-by-name : Q a → P a
  alone-by-name q = rw shut q

  no-equation : Q a → P a
  no-equation q = rw (shut, e) q

  before-a-term : Q b → P a
  before-a-term q = rw (p, shut) q

  at-a-term : P a → Q b
  at-a-term h = rw (shut, p) at h

  applied : P a → Q b
  applied h = rw (e b, p) at h

  no-occurrence : P b → Q b
  no-occurrence h = rw (shut, p) at h

  not-closed : P a
  not-closed = rw (p, e)

  idle : P b → P a
  idle h = rw (p, e b) h

  serves : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves l = rw (l, e)

  serves-applied : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves-applied l = rw (l, e a)
"#;
    with(src, |c| {
        for (n, entry) in [
            ("alone", "e"),
            ("alone-by-name", "shut"),
            ("no-equation", "shut"),
            ("before-a-term", "shut"),
            ("at-a-term", "shut"),
            ("applied", "e b"),
            ("no-occurrence", "shut"),
            ("not-closed", "e"),
            ("idle", "e b"),
        ] {
            let (said, told) = (said_of(c, n), format!("`{entry}` states an `↔`"));
            assert_eq!(said.matches(&told).count(), 1, "{n}: {said}");
            assert!(!said.contains("unfolding"), "{n}: {said}");
            let stands = verdict(c, n).0 == Status::Admitted;
            assert_eq!(stands, n == "idle", "{n}: {said}");
        }
        for n in ["serves", "serves-applied"] {
            admitted(c, &[n]);
            assert_eq!(said_of(c, n), "", "{n}");
        }
    });
}

/// A note tells of a declared function that does not unfold where the form stands, and of a lemma that does nothing.
#[test]
fn a_function_that_cannot_be_opened_is_noted() {
    let src = r#"dbl : ℕ → ℕ
dbl n = n + n

idle : (n : ℕ) → n ≡ n → ℕ × (n ≡ n)
idle n p = (n, p)

mod _ (P Q : ℕ → Type 0) (a : ℕ) (e : (n : ℕ) → P n ↔ Q n) where
  shut : ℕ × Q (dbl a) → ℕ × P (dbl a)
  shut h = simp (dbl, e) h

  does-nothing : Q a → P a
  does-nothing h = simp (idle, e) h
"#;
    with(src, |c| {
        for n in ["shut", "does-nothing"] {
            admitted(c, &[n]);
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let told = |(_, note): &(_, String)| note.contains("does not unfold here");
            assert!(d.notes.iter().any(told), "{n}: {:?}", d.notes);
        }
    });
}

/// Nor is a declared lemma rewritten by the fact that it is itself, whole or applied.
#[test]
fn a_declared_lemma_is_not_rewritten_by_itself() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"Q : ℕ → Type 0
Q n = n ≡ n

qq : (n : ℕ) → Q n
unfolding Q
qq n = refl

whole : (n : ℕ) → Unit {0}
whole = simp (qq, true-and) at qq

a-call : Unit {0}
a-call = simp (qq, true-and) at (qq zero)
"#
    );
    with(&src, |c| {
        for n in ["whole", "a-call"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Rejected, "{n}: {said}");
            assert!(said.contains("does not unfold here"), "{n}: {said}");
        }
    });
}

/// The halves of an `↔` are places, and a fact that applies an argument under a binder is no rule: the primer's ways round pass.
#[test]
fn the_ways_round_the_halves_and_an_applied_argument() {
    let src = r#"curry : {A B C : Type 0} → (A × B → C) ↔ (A → B → C)
curry = (λ f x y. f (x, y), λ f h. f h.0 h.1)

itself : {A : Type 0} → (A ↔ A) ↔ Unit {0}
itself = (λ _. tt, λ _. (λ a. a, λ a. a))

data Some (A : Type 0) : Type 0 where
  some : A → Some A

hit : (f : ℕ → ℕ) (a : ℕ) → Some ((x : ℕ) × f x ≡ f a)
hit f a = some (a, refl)

mod _ (P A B C : Type 0) (e : P ↔ A × B) (f : ℕ → ℕ) (a : ℕ) where
  curried : P ↔ A × B
  curried = simp (e, curry) (λ x. x, λ x. x)

  with-the-lemma : P ↔ A × B
  with-the-lemma = simp (e, curry, itself)

  in-a-pair : A × (B × C → P) ↔ A × (B → C → P)
  in-a-pair = simp (itself, curry)

  by-search : A × (B × C → P) ↔ A × (B → C → P)
  by-search = simp (itself, curry) search

  bare : Some ((x : ℕ) × f x ≡ f a)
  bare = simp (hit, curry) tt

  written : Some ((x : ℕ) × f x ≡ f a)
  written = simp (hit f, curry) tt
"#;
    with(src, |c| {
        admitted(c, &["with-the-lemma", "by-search", "written"]);
        for n in ["curried", "in-a-pair", "bare"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Rejected, "{n}: {said}");
        }
    });
}

/// A level that nothing can show is asked for, though another place, read under its binders, is no instance of the lemma. And the refusal
/// says where an `↔` lemma is tried.
#[test]
fn a_level_that_nothing_shows_is_asked_for() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"phantom {ℓ ℓ''} : {X : Type ℓ} → (Unit {0} × X) ↔ X
phantom = true-and

asked : (R S P : Type 0) → (R × S → P) → R × S → Unit {0} × P
asked R S P h = simp phantom h
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "asked");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(said.contains("write its level arguments"), "{said}");
        assert!(said.contains("read as a pair"), "{said}");
    });
}

/// What is no such equation: a fact in a list with no `↔` equation as it is written; a definition that is listed to be opened; a
/// negation; a family of types; a lemma that ends in one of its own variables.
#[test]
fn what_is_no_equation_with_unit() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"abbrev twice : ℕ → ℕ
twice n = n + n

mod _ (P U : ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → P n ↔ U n) where
  -- the rounds by paths are all that there are
  no-iff : U (a + zero) → U a
  no-iff h = simp (+-zero, u) at h

  -- `ℕ` stays, though `twice` ends in it
  opened : (ℕ → P (a + a)) → ℕ → U (twice a)
  opened h = simp (twice, ← e) h

  negation : (n : ¬ R) → (⊥ → P a) → ⊥ → U a
  negation n h = simp (n, ← e) h

  -- a plain function is no lemma: `S` stays
  plain : (S : Type 0) (f : R → S) → (S → P a) → S → U a
  plain S f h = simp (f, ← e) h

  variable : (ex : (A : Type 0) → ⊥ → A) → (R → P a) → R → U a
  variable ex h = simp (ex, ← e) h
"#
    );
    with(&src, |c| {
        admitted(c, &["no-iff", "opened", "negation", "plain", "variable"])
    });
}

/// A record type of three fields or more is flat, and has no pair in it for a law about pairs to fit. Each tail of it is tried as the
/// pair of its first field and the rest, and what that becomes takes the tail's place.
#[test]
fn a_law_about_pairs_fits_a_tail_of_a_flat_record_type() {
    let src = format!(
        "{CONGRUENCES}{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (R S : Type 0) (a : ℕ) (u : (n : ℕ) → U n) where
  first : R × P a → Unit {0} × R × P a
  first h = simp true-and h

  middle : R × P a → R × Unit {0} × P a
  middle h = simp true-and h

  last : R × P a → R × P a × Unit {0}
  last h = simp and-true h

  -- what the tail becomes is a record type, whose fields take the tail's place
  of-four : R × S × P a → R × Unit {0} × S × P a
  of-four h = simp true-and h

  -- under a field that the tail mentions
  dependent : (n : ℕ) × P n → (n : ℕ) × Unit {0} × P n
  dependent h = simp true-and h

  dependent-of-four : (n : ℕ) × R × P n → (n : ℕ) × R × Unit {0} × P n
  dependent-of-four h = simp true-and h

  dependent-spliced : (n : ℕ) × R × P n → (n : ℕ) × Unit {0} × R × P n
  dependent-spliced h = simp true-and h

  first-forth : Unit {0} × R × P a → R × P a
  first-forth h = simp true-and at h

  middle-forth : R × Unit {0} × P a → R × P a
  middle-forth h = simp true-and at h

  of-four-forth : R × Unit {0} × S × P a → R × S × P a
  of-four-forth h = simp true-and at h

  dependent-forth : (n : ℕ) × Unit {0} × P n → (n : ℕ) × P n
  dependent-forth h = simp true-and at h

  dependent-spliced-forth : (n : ℕ) × Unit {0} × R × P n → (n : ℕ) × R × P n
  dependent-spliced-forth h = simp true-and at h

  -- a last field that is a record type in the text stays one field
  nested : R × (S × P a) → R × Unit {0} × (S × P a)
  nested h = simp true-and h

  nested-forth : (n : ℕ) × Unit {0} × (S × P n) → (n : ℕ) × (S × P n)
  nested-forth h = simp true-and at h

  several : R × P a → Unit {0} × R × Unit {0} × P a × Unit {0}
  several h = simp (true-and, and-true) h

  -- "there is an n with U n and P n", where a fact proves U n
  exists : ∥ ((n : ℕ) × P n) ∥₁ → ∥ ((n : ℕ) × U n × P n) ∥₁
  exists h = simp (u, true-and, trunc) h

abbrev carried : (R S : Type 0) → R × Unit {0} × S → R × S
unfolding true-and
carried R S h = simp true-and at h

computes : (R S : Type 0) (r : R) (s : S) → carried R S (r, tt, s) ≡ (r, s)
unfolding true-and
computes R S r s = refl
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "first",
                "middle",
                "last",
                "of-four",
                "dependent",
                "dependent-of-four",
                "dependent-spliced",
                "first-forth",
                "middle-forth",
                "of-four-forth",
                "dependent-forth",
                "dependent-spliced-forth",
                "nested",
                "nested-forth",
                "several",
                "exists",
                "carried",
                "computes",
            ],
        );
    });
}

/// A lemma's variable that stands applied to variables which the lemma's own side binds, no two alike, is found by the second reading:
/// where `p x` stands under `(x : A) → …`, `p` is what stands there in the place, under `λ x`.
#[test]
fn a_variable_applied_to_bound_variables_is_found() {
    let src = r#"mod _ (A S : Type 0) (P Q : A → Type 0) (R : A → A → Type 0) (B : A → Type 1) (g : A → A) (T : (A → A) → A) (W : A → Type 0)
    (all-and : (p q : A → Type 0) → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x)))
    (ex-eq : (f : A → A) (p : A → Type 0) → ((b : A) × ((a : A) × (f a ≡ b)) × p b) ↔ ((a : A) × p (f a)))
    (turn : (r : A → A → Type 0) → ((x y : A) → r y x) ↔ S)
    (twice : (p : A → Type 0) → ((x : A) → p x × p x) ↔ ((x : A) → p x))
    (by-a-path : (f : A → A) → T (λ x. g (f x)) ≡ g (T f)) where
  plain : ((x : A) → P x) × ((x : A) → Q x) → (x : A) → P x × Q x
  plain h = simp all-and h

  forth : ((x : A) → P x × Q x) → ((x : A) → P x) × ((x : A) → Q x)
  forth h = simp all-and at h

  -- what stands there need not be a call at the variable
  compound : ((x : A) → P (g x)) × ((x : A) → R x x) → (x : A) → P (g x) × R x x
  compound h = simp all-and h

  -- nor mention it
  constant : ((x : A) → S) × ((x : A) → Q x) → (x : A) → S × Q x
  constant h = simp all-and h

  -- under two binders, of which each variable is applied to one
  nested : (a : A) × P (g a) → (b : A) × ((a : A) × (g a ≡ b)) × P b
  nested h = simp ex-eq h

  -- in another order than they are bound in
  turned : S → (x y : A) → R y x
  turned h = simp turn h

  -- met again, it must stand for the same
  again : ((x : A) → P x) → (x : A) → P x × P x
  again h = simp twice h

  -- in a round by paths
  a-path : W (g (g (T (λ x. x)))) → W (T (λ x. g (g x)))
  a-path h = simp by-a-path h

  not-the-same : ((x : A) → P x) → (x : A) → P x × Q x
  not-the-same h = simp twice h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "plain", "forth", "compound", "constant", "nested", "turned", "again", "a-path",
            ],
        );
        let (status, kind, said) = verdict(c, "not-the-same");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// Met again where another type stands, the variable is given up: nothing is compared at a type that it does not have. And it may stand
/// alone besides, before or after.
#[test]
fn an_applied_variable_met_again() {
    let src = r#"mod _ (A S : Type 0) (P : A → Type 0) (Q : (X Y : Type 0) → X → Y → Type 0) (h : A → A × A)
    (law : (X : Type 0) (p : A → X) → ((x : A) → Q X X (p x) (p x)) ↔ S)
    (alone-last : (p : A → Type 0) → (((x : A) → p x) × (p ≡ p)) ↔ S)
    (alone-first : (p : A → Type 0) → ((p ≡ p) × ((x : A) → p x)) ↔ S) where
