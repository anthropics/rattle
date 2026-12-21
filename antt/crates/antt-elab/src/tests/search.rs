// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message: what was found and then the advice, as antt prints them) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first
            .map(|e| crate::message::antt_syntax::message(&e.message))
            .unwrap_or_default(),
    )
}

/// The matter of declaration `n`'s first error, as the report writes it.
fn data(c: &Checked, n: &str) -> String {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let mut o = serde_json::json!({});
    crate::report::matter_json(&mut o, &d.errors[0].message, &|_| serde_json::Value::Null);
    o.to_string()
}

/// The steps of the own work of `d`'s dearest call, in which its bounds are stated; 0 if the declaration is cheap.
pub(super) fn own_steps(d: &crate::session::DeclReport) -> u64 {
    d.spent
        .as_ref()
        .and_then(|it| it.tactic_calls.first())
        .map_or(0, |it| it.steps)
}

/// How many searches of the kind `form` the refusal of `d` lists as made.
pub(super) fn passes_told(d: &crate::session::DeclReport, form: &str) -> usize {
    let mut o = serde_json::json!({});
    for e in d.errors.iter().take(1) {
        crate::report::matter_json(&mut o, &e.message, &|_| serde_json::Value::Null);
    }
    let passes = o["matter"]["found"]["searched"]["passes"].as_array();
    let made = |it: &&serde_json::Value| it["form"] == form && !it["ended"].is_null();
    passes.into_iter().flatten().filter(made).count()
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n

≤-zero : (n : ℕ) → zero ≤ n
≤-zero n = z≤ n

≤-suc : (m n : ℕ) → m ≤ n → suc m ≤ suc n
≤-suc m n h = s≤ m n h

≤-refl : (n : ℕ) → n ≤ n
≤-refl zero = z≤ zero
≤-refl (suc n) = s≤ n n (≤-refl n)

≤-step : (m n : ℕ) → m ≤ n → m ≤ suc n
≤-step zero n h = z≤ (suc n)
≤-step (suc m) zero h = elim h [ ]
≤-step (suc m) (suc n) (s≤ _ _ h) = s≤ m (suc n) (≤-step m n h)

≤-trans : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero b c p q = z≤ c
≤-trans (suc a) zero c p q = elim p [ ]
≤-trans (suc a) (suc b) zero p q = elim q [ ]
≤-trans (suc a) (suc b) (suc c) (s≤ _ _ p) (s≤ _ _ q) = s≤ a c (≤-trans a b c p q)

suc-path : (m n : ℕ) → m ≡ n → suc m ≡ suc n
suc-path m n p = λ i. suc (p i)
"#;

/// What `search` proves: by a hypothesis, by a listed term, by `refl`, by lemmas applied backward (abstract ones too), their
/// premises proved in turn; a function type is entered; a lemma that ends in a path is applied whole; a set's members are rules.
/// A hypothesis counts whether or not it is listed.
#[test]
fn search_proves_by_hypotheses_and_listed_lemmas() {
    let src = format!(
        "{PRE}
by-a-hypothesis : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis m n h = search m

by-refl : (n : ℕ) → suc n ≡ suc n
by-refl n = search n

one-lemma : (n : ℕ) → n ≤ n
one-lemma n = search ≤-refl

three-deep : (k : ℕ) → k ≤ suc (suc k)
three-deep k = search (≤-step, ≤-refl)

on-a-hypothesis : (m n : ℕ) → m ≤ n → suc m ≤ suc (suc n)
on-a-hypothesis m n h = search (≤-step, ≤-suc)

entered : (m n : ℕ) → m ≤ n → m ≤ suc n
entered = search ≤-step

a-hypothesis-that-is-a-function : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
a-hypothesis-that-is-a-function P step base = search base

a-path-whole : (m n : ℕ) → m ≡ n → suc (suc m) ≡ suc (suc n)
a-path-whole m n p = search suc-path

a-listed-term : (m n : ℕ) → suc m ≤ suc (suc m)
a-listed-term m n = search (≤-suc, ≤-step m m (≤-refl m))

twice : ℕ → ℕ
twice n = suc n

twice-zero : twice zero ≡ suc zero
unfolding twice
twice-zero = λ _. suc zero

ruleset Twice = (twice-zero, ≤-refl)

a-constant : twice zero ≡ suc zero
a-constant = search twice-zero

a-constant-of-a-set : twice zero ≡ suc zero
a-constant-of-a-set = search Twice

-- a term that is a function is a given and a rule at once: here the given closes the goal, and no note calls the entry idle
a-function-given : (m n : ℕ) → m ≤ n → m ≤ suc n
a-function-given m = search (≤-step m)

ruleset Order = (≤-step, ≤-refl, ≤-suc)

by-a-set : (k : ℕ) → suc k ≤ suc (suc k)
by-a-set k = search Order
"
    );
    with(&src, |c| {
        for n in [
            "by-a-hypothesis",
            "by-refl",
            "one-lemma",
            "three-deep",
            "on-a-hypothesis",
            "entered",
            "a-hypothesis-that-is-a-function",
            "a-path-whole",
            "a-listed-term",
            // (a declared constant is a rule with no premise, a set's member like an entry)
            "a-constant",
            "a-constant-of-a-set",
            "a-function-given",
            "by-a-set",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let d = (c.decls.iter().find(|d| d.name == "a-function-given")).expect("declared");
        assert!(d.notes.is_empty(), "{:?}", d.notes);
    });
}

/// `search` with no list proves what the hypotheses prove: by one of the goal's type, by `refl`, by one that is a function, its
/// premises proved in turn, and through a function type, whose argument becomes a hypothesis. The bare name is a call at the end
/// of a clause (before a `where` too), before `in`, as the last of a function's arguments and in parentheses. Where a lemma is
/// wanted it is refused, and the refusal says that this call has no list, and how to give it one.
#[test]
fn search_with_no_list_proves_by_the_hypotheses() {
    let src = format!(
        "{PRE}
by-a-hypothesis : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis m n h = search

by-refl : (n : ℕ) → suc n ≡ suc n
by-refl n = search

by-a-function : (P : ℕ → Type 0) (step : (n : ℕ) → P n → P (suc n)) (base : P zero) → P (suc (suc zero))
by-a-function P step base = search

entered : (P Q : Type 0) → (P → Q) → P → Q
entered P Q = search

the-last-argument : (f : (m n : ℕ) → m ≤ n → ℕ) (m n : ℕ) → m ≤ n → ℕ
the-last-argument f m n h = f m n search

in-parentheses : (f : (m n : ℕ) → m ≤ n → ℕ → ℕ) (m n : ℕ) → m ≤ n → ℕ
in-parentheses f m n h = f m n (search) zero

before-a-where : (m n : ℕ) → m ≤ n → m ≤ n
before-a-where m n h = search
  where
    k : ℕ
    k = zero

in-a-let : (m n : ℕ) → m ≤ n → m ≤ n
in-a-let m n h = let p : m ≤ n = search in p

wants-a-lemma : (n : ℕ) → n ≤ n
wants-a-lemma n = search
"
    );
    with(&src, |c| {
        for n in [
            "by-a-hypothesis",
            "by-refl",
            "by-a-function",
            "entered",
            "the-last-argument",
            "in-parentheses",
            "before-a-where",
            "in-a-let",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (s, k, m) = verdict(c, "wants-a-lemma");
        assert_eq!((s, k), (Status::Rejected, Some(EK::NoProofFound)), "{m}");
        assert!(
            m.contains("No hypothesis fits the goal as it stands")
                && m.contains("this `search` has no list")
                && !m.contains("of the list")
                && !m.contains("listed term"),
            "{m}"
        );
    });
}

/// An UNKNOWN (spec §4.13, "`search`"): an argument of a rule that the goal does not show, and on which a premise depends, is settled by the
/// hypothesis or the listed term that closes that premise. If a later premise then fails, the next one that closes it is taken. The premises
/// that are left, which then hold no unknown, are searched for like any goal. No lemma is applied to a premise that holds an unknown. The
/// search with unknowns is made only where the search without them has found nothing.
#[test]
fn search_settles_an_unknown_by_what_closes_a_premise() {
    let src = format!(
        "{PRE}
abbrev middle-term : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
middle-term a b c p q = search ≤-trans

what-was-found : (a b c : ℕ) (p : a ≤ b) (q : b ≤ c) → middle-term a b c p q ≡ ≤-trans a b c p q
what-was-found a b c p q = λ _. ≤-trans a b c p q

-- the innermost hypothesis that closes the first premise, `r`, leaves the second unproved: `p` is taken next
abbrev goes-back : (a b d c : ℕ) → a ≤ b → b ≤ c → a ≤ d → a ≤ c
goes-back a b d c p q r = search ≤-trans

by-the-second : (a b d c : ℕ) (p : a ≤ b) (q : b ≤ c) (r : a ≤ d) → goes-back a b d c p q r ≡ ≤-trans a b c p q
by-the-second a b d c p q r = λ _. ≤-trans a b c p q

a-listed-term : (a b c : ℕ) → ((x : ℕ) → x ≤ b) → b ≤ c → a ≤ c
a-listed-term a b c f q = search (≤-trans, f a)

≤-two : (n : ℕ) → n ≤ suc (suc n)
≤-two n = ≤-step n (suc n) (≤-step n n (≤-refl n))

then-by-a-lemma : (a b : ℕ) → a ≤ b → a ≤ suc (suc b)
then-by-a-lemma a b p = search (≤-trans, ≤-two)

a-hypothesis-is-the-rule : (P : ℕ → Type 0) (Q : Type 0) (f : (n : ℕ) → P n → Q) (k : ℕ) → P k → Q
a-hypothesis-is-the-rule P Q f k h = search

two-at-once : (R : ℕ → ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → R m n → Q) (a b : ℕ) → R a b → Q
two-at-once R Q f a b h = search

one-after-the-other : (P S : ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → P m → S n → Q) (a b : ℕ) → P a → S b → Q
one-after-the-other P S Q f a b h g = search

-- the later of two is settled first
out-of-order : (P S : ℕ → Type 0) (Q : Type 0) (f : (m n : ℕ) → S n → P m → Q) (a b : ℕ) → P a → S b → Q
out-of-order P S Q f a b h g = search

-- `Bound b a` does not depend on `b`, by computing, though it mentions it: it is proved, by a lemma, once `p` has settled `b`
abbrev Bound : ℕ → ℕ → Type 0
Bound limit m = m ≤ m

bound-by : (limit m : ℕ) → Bound limit m
bound-by limit m = ≤-refl m

bounded-trans : (a b c : ℕ) → Bound b a → a ≤ b → b ≤ c → a ≤ c
bounded-trans a b c _ p q = ≤-trans a b c p q

a-premise-that-drops-it : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
a-premise-that-drops-it a b c p q = search (bound-by, bounded-trans)

-- what is proved without an unknown keeps its proof, though one through `≤-trans` is shallower
abbrev as-before : (a b c : ℕ) → a ≤ b → b ≤ suc (suc c) → a ≤ c → a ≤ suc (suc c)
as-before a b c p q r = search (≤-step, ≤-trans)

by-the-steps : (a b c : ℕ) (p : a ≤ b) (q : b ≤ suc (suc c)) (r : a ≤ c) → as-before a b c p q r ≡ ≤-step a (suc c) (≤-step a c r)
by-the-steps a b c p q r = λ _. ≤-step a (suc c) (≤-step a c r)

≤-next : (n : ℕ) → n ≤ suc n
≤-next n = ≤-step n n (≤-refl n)

-- nothing closes `a ≤ ?`; `h` closes `? ≤ c`, and `a ≤ suc a` is then a goal like any other
the-second-premise-settles-it : (a c : ℕ) → suc a ≤ c → a ≤ c
the-second-premise-settles-it a c h = search (≤-trans, ≤-next)

-- a listed constant closes a premise as any listed term does
one≤two : suc zero ≤ suc (suc zero)
one≤two = ≤-next (suc zero)

two≤three : suc (suc zero) ≤ suc (suc (suc zero))
two≤three = ≤-next (suc (suc zero))

by-constants : suc zero ≤ suc (suc (suc zero))
by-constants = search (≤-trans, one≤two, two≤three)

-- a hypothesis comes before a listed constant, as at a goal
abbrev the-hypothesis-first : suc zero ≤ suc (suc zero) → suc (suc zero) ≤ suc (suc (suc zero)) → suc zero ≤ suc (suc (suc zero))
the-hypothesis-first h q = search (≤-trans, one≤two)

by-the-hypothesis : (h : suc zero ≤ suc (suc zero)) (q : suc (suc zero) ≤ suc (suc (suc zero))) → the-hypothesis-first h q ≡ ≤-trans (suc zero) (suc (suc zero)) (suc (suc (suc zero))) h q
by-the-hypothesis h q = λ _. ≤-trans (suc zero) (suc (suc zero)) (suc (suc (suc zero))) h q

-- it would be proved if `≤-next` were applied at `a ≤ ?`
no-lemma-at-an-unknown : (a : ℕ) → a ≤ suc (suc a)
no-lemma-at-an-unknown a = search (≤-trans, ≤-next)

-- a premise that is the unknown itself would be closed by anything
nothing-is-guessed : (Q : Type 0) (f : (A : Type 0) → A → Q) → ℕ → Q
nothing-is-guessed Q f n = search
"
    );
    with(&src, |c| {
        for n in [
            "middle-term",
            "what-was-found",
            "goes-back",
            "by-the-second",
            "a-listed-term",
            "then-by-a-lemma",
            "a-hypothesis-is-the-rule",
            "two-at-once",
            "one-after-the-other",
            "out-of-order",
            "the-second-premise-settles-it",
            "by-constants",
            "the-hypothesis-first",
            "by-the-hypothesis",
            "a-premise-that-drops-it",
            "as-before",
            "by-the-steps",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (the constant closed a premise in no proof: a note says that it was of no use)
        let d = (c.decls.iter().find(|d| d.name == "the-hypothesis-first")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("`search` made no use of `one≤two`")),
            "{:?}",
            d.notes
        );
        for n in ["no-lemma-at-an-unknown", "nothing-is-guessed"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
        }
    });
}

#[test]
fn a_level_that_only_a_premise_shows_is_settled_by_what_closes_it() {
    let src = format!(
        "{PRE}
axiom As {{κ}} : Type (κ + 1)

axiom Ent {{α β}} : As {{α}} → As {{β}} → Type (α ⊔ β)

axiom via {{α β γ}} : (P : As {{α}}) (Q : As {{β}}) (R : As {{γ}}) → Ent P Q → Ent Q R → Ent P R

the-middle {{κ}} : (P R : As {{0}}) (Q : As {{κ}}) → Ent P Q → Ent Q R → Ent P R
the-middle P R Q h k = search via

goes-back {{κ}} : (P R : As {{0}}) (Q : As {{1}}) (S : As {{κ}}) → Ent P Q → Ent Q R → Ent P S → Ent P R
goes-back P R Q S h k j = search via

twice {{κ}} : (P S : As {{0}}) (Q : As {{1}}) (R : As {{κ}}) → Ent P Q → Ent Q R → Ent R S → Ent P S
twice P S Q R h k j = search via

by-grw {{κ}} : (P Q R : As {{κ}}) → Ent P Q → Ent Q R → Ent P R
by-grw P Q R h k = grw (h, via) k

axiom and {{α β}} : As {{α}} → As {{β}} → As {{α ⊔ β}}

axiom and-mono {{α β γ δ}} : (P : As {{α}}) (P' : As {{β}}) (Q : As {{γ}}) (Q' : As {{δ}}) → Ent P P' → Ent Q Q' → Ent (and P Q) (and P' Q')

axiom same {{α}} : (P : As {{α}}) → Ent P P

under-a-congruence {{κ}} : (P Q : As {{κ}}) (R : As {{1}}) → Ent P Q → Ent (and P R) (and Q R)
under-a-congruence P Q R h = grw (h, via, and-mono, same)

axiom top {{κ}} : As {{κ}}

axiom Good : ℕ → Type 0

axiom good {{κ}} : (n : ℕ) → Ent (top {{κ}}) (top {{κ}}) → Good n

no-term-is-open {{κ}} : Ent (top {{κ}}) (top {{κ}}) → Good zero
no-term-is-open h = search good

axiom Fixes {{κ}} : (ℕ → ℕ) → Type 0

axiom fixes {{μ ν}} : Fixes {{μ ⊔ ν}} (λ y. y)

in-a-join {{κ}} : Fixes {{κ}} (λ y. y)
in-a-join = search fixes

axiom equal {{α}} : (A : Type α) (x y : A) → x ≡ y → Good (suc zero) → Good zero

by-a-type {{κ}} : (P Q : As {{κ}}) → P ≡ Q → Good (suc zero) → Good zero
by-a-type P Q e g = search equal

data Box {{κ}} : Type κ where
  box : ℕ → Box

axiom boxed {{κ}} : (x : ℕ) → ◌≡◌ {{A = Box {{κ}}}} (box zero) (box x) → Good zero

refl-tells-no-level : Good zero
refl-tells-no-level = search boxed

nothing-closes-it {{κ}} : Ent (top {{κ}}) (top {{0}}) → Good zero
nothing-closes-it h = search good
"
    );
    with(&src, |c| {
        for n in "the-middle goes-back twice by-grw under-a-congruence in-a-join by-a-type no-term-is-open"
            .split(' ')
        {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        let (status, kind, said) = verdict(c, "refl-tells-no-level");
        assert!(
            status == Status::Admitted || kind == Some(EK::NoProofFound),
            "{said}"
        );
        let (_, kind, said) = verdict(c, "nothing-closes-it");
        assert_eq!(kind, Some(EK::NoProofFound));
        assert!(said.contains("left unproved: `good`"), "{said}");
    });
}

/// The hypotheses are what the author could write where `search` stands, the last bound in the text first. The
/// right-hand side of a clause that matches is read twice, in two kernel contexts, and both readings find one proof.
#[test]
fn the_hypotheses_are_what_the_author_could_write() {
    let src = format!(
        "{PRE}
data One (A : Type 0) : Type 0 where
  one : A → One A

data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

-- at the compiler's leaf `q` is bound again after the field `p`
abbrev the-last-in-the-text : (a b : ℕ) → a ≤ b → One (a ≤ b) → a ≤ b
the-last-in-the-text a b q (one p) = search

it-is-p : (a b : ℕ) (q p : a ≤ b) → the-last-in-the-text a b q (one p) ≡ p
it-is-p a b q p = λ _. p

abbrev the-last-again : (a b : ℕ) → One (a ≤ b) → a ≤ b → a ≤ b
the-last-again a b (one p) q = search

it-is-q : (a b : ℕ) (p q : a ≤ b) → the-last-again a b (one p) q ≡ q
it-is-q a b p q = λ _. q

-- the induction hypothesis has no name here
abbrev not-the-hypothesis : ℕ → ℕ
not-the-hypothesis zero = zero
not-the-hypothesis (suc n) = search

it-is-n : (n : ℕ) → not-the-hypothesis (suc n) ≡ n
it-is-n n = λ _. n

-- here it has one
named : (n : ℕ) → T n
named = elim [ zero ↦ tz | suc (n → ih) ↦ ts n (search) ]

-- `search` writes no recursive call
no-recursive-call : (n : ℕ) → T n
no-recursive-call zero = tz
no-recursive-call (suc n) = ts n (search)

-- a variable that is bound as `_`, and one that another of its name hides
blank : (a b : ℕ) → a ≤ b → a ≤ b
blank a b _ = search

hidden : (a b : ℕ) → a ≤ b → ℕ → a ≤ b
hidden a b p = λ p. search

-- an implicit argument that the text does not bind, and one that it binds
unbound : {{n : ℕ}} → T n → ℕ
unbound t = search

bound : {{n : ℕ}} → T n → ℕ
bound {{n = n}} t = search

-- the scrutinee of an `elim` may not be written in its cases
scrutinee : ℕ → ℕ
scrutinee b = elim b [ zero ↦ search | suc _ ↦ zero ]

-- a `where`-bound function is no variable
helper : (a : ℕ) → ℕ → a ≤ a
helper a zero = ≤-refl a
helper a (suc n) = search
  where
    r : a ≤ a
    r = ≤-refl a

-- what `search` has entered counts, whatever it is called
entered : (a b : ℕ) → a ≤ b → a ≤ b
entered a b = search
"
    );
    with(&src, |c| {
        for n in [
            "the-last-in-the-text",
            "it-is-p",
            "the-last-again",
            "it-is-q",
            "not-the-hypothesis",
            "it-is-n",
            "named",
            "bound",
            "entered",
        ] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {m}");
        }
        for n in [
            "no-recursive-call",
            "blank",
            "hidden",
            "unbound",
            "scrutinee",
            "helper",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            // (the refusal says what counts)
            assert!(
                m.contains("the hypotheses, which are the variables that can be written where the call stands"),
                "{n}: {m}"
            );
        }
    });
}

/// A hypothesis whose match with a premise settles no unknown is not compared with it. The matcher's first reading takes two Πs for a fit
/// unread, so every function-typed hypothesis would be compared with every premise that shows its unknown under a binder, at each rule
/// that fits, and no count bounds that. Here a call that fails: three such premises, twelve such hypotheses, and three rules
/// `Q → Q` on which the count is spent. (It takes 142,980 steps; compared, it took 347,577; the search without unknowns alone takes 58,629.)
#[test]
fn a_closer_that_settles_no_unknown_is_not_compared() {
    let hyps = |of: &dyn Fn(usize) -> String| (0..12).map(of).collect::<Vec<_>>().join(" ");
    let src = format!(
        "{PRE}
data Holds (A : Type 0) : A → Type 0 where
  mk : (a : A) → Holds A a

dear : (Q : Type 0) (f0 f1 f2 : ℕ → ℕ → ℕ) (t : (b : ℕ) → ((x : ℕ) → Holds ℕ (f0 x b)) → ((x : ℕ) → Holds ℕ (f1 x b)) → ((x : ℕ) → Holds ℕ (f2 x b)) → Q) (g0 g1 g2 : Q → Q) {} → Q
dear Q f0 f1 f2 t g0 g1 g2 {} = search
",
        hyps(&|n| format!("(h{n} : (x : ℕ) → Holds ℕ (f{} x x))", n % 3)),
        hyps(&|n| format!("h{n}")),
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "dear");
        assert_eq!((s, k), (Status::Rejected, Some(EK::NoProofFound)), "{m}");
        let d = (c.decls.iter().find(|d| d.name == "dear")).expect("declared");
        assert!(d.steps.elaboration < 200_000, "{}", d.steps.elaboration);
    });
}

/// What it refuses, and what the refusal tells: that every way was tried, or the bound that was met; and the rules that fit the
/// goal. A lemma with an argument that its conclusion does not show (transitivity's middle term) fits, and fails if nothing at hand shows that argument. `←` stands
/// only on an entry that ends in a path. The name is `Prim`'s, and a file's own `search` shadows it.
#[test]
fn what_search_refuses() {
    let src = format!(
        "{PRE}
nothing-fits : (m n : ℕ) → m ≤ n
nothing-fits m n = search ≤-refl

a-premise-fails : (m n : ℕ) → m ≤ suc n
a-premise-fails m n = search ≤-step

too-deep : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
too-deep k = search (≤-step, ≤-refl)

nothing-shows-the-middle-term : (a c : ℕ) → a ≤ c
nothing-shows-the-middle-term a c = search ≤-trans

many : (P : ℕ → Type 0) (f : ℕ → ℕ → ℕ → ℕ) (a b c d e : ℕ) (s : (n : ℕ) → P (f a n n) → P n) (t : (n : ℕ) → P (f b n n) → P n)
    (u : (n : ℕ) → P (f c n n) → P n) (v : (n : ℕ) → P (f d n n) → P n) (w : (n : ℕ) → P (f e n n) → P n) → P a
many P f a b c d e s t u v w = search s

-- six points, each `≤` each other, none `≤ c`: every field that closes `… ≤ ?` leads on to five more
many-ways : (a b d e f g c : ℕ) → (a ≤ b) × (a ≤ d) × (a ≤ e) × (a ≤ f) × (a ≤ g) × (b ≤ a) × (b ≤ d) × (b ≤ e) × (b ≤ f) × (b ≤ g) × (d ≤ a) × (d ≤ b) × (d ≤ e) × (d ≤ f) × (d ≤ g) × (e ≤ a) × (e ≤ b) × (e ≤ d) × (e ≤ f) × (e ≤ g) × (f ≤ a) × (f ≤ b) × (f ≤ d) × (f ≤ e) × (f ≤ g) × (g ≤ a) × (g ≤ b) × (g ≤ d) × (g ≤ e) × (g ≤ f) → a ≤ c
many-ways a b d e f g c h = search ≤-trans

turned : (n : ℕ) → n ≤ n
turned n = search (← ≤-refl)

-- the two ends convert at the start of the line of types, and the constant path is still ill typed
over-a-line : (n : ℕ) (p : n ≡ n) (P : ℕ → Type 0) (x : P n) → (i : 𝕀) → P (p i) [ i = 0 ↦ x | i = 1 ↦ x ]
over-a-line n p P x = search x

-- there is no `Prop`: a goal that is data is proved like any other, and a note tells of the entry that was of no use
data-too : (m n : ℕ) → ℕ
data-too m n = search ≤-refl

-- in a signature the term found is part of what others read: a note shows it
abbrev Fam : (n : ℕ) → n ≤ suc n → Type 0
Fam n _ = ℕ

in-a-signature : (n : ℕ) → Fam n (search (≤-step, ≤-refl))
in-a-signature n = n

data Box : Type 0 where
  box : (n : ℕ) → Fam n (search (≤-step, ≤-refl)) → Box

record Rec : Type 0 where
  size : ℕ
  held : Fam size (search (≤-step, ≤-refl))

in-a-body : (n : ℕ) → n ≤ suc n
in-a-body n = search (≤-step, ≤-refl)

-- others compute with the body of an `abbrev`, its `where`-bound functions included: there too a note shows the term found
abbrev in-an-abbrev : (n : ℕ) → n ≤ suc n
in-an-abbrev n = search (≤-step, ≤-refl)

abbrev under-an-abbrev : (n : ℕ) → n ≤ suc n
under-an-abbrev n = go
  where
    go : n ≤ suc n
    go = search (≤-step, ≤-refl)

-- (a call in the signature of an `abbrev` gets the note for signatures)
abbrev an-abbrevs-signature : (n : ℕ) → Fam n (search (≤-step, ≤-refl))
an-abbrevs-signature n = n

-- the mark of a `mutual` block stands on the block
mutual
  data E : Type 0 where
    ez : E
    es : O → E
  data O : Type 0 where
    os : E → O

abbrev mutual
  in-an-abbrev-block : E → zero ≤ suc zero
  in-an-abbrev-block ez = search (≤-step, ≤-refl)
  in-an-abbrev-block (es o) = its-twin o
  its-twin : O → zero ≤ suc zero
  its-twin (os e) = in-an-abbrev-block e

mutual
  in-an-abstract-block : E → zero ≤ suc zero
  in-an-abstract-block ez = search (≤-step, ≤-refl)
  in-an-abstract-block (es o) = the-other o
  the-other : O → zero ≤ suc zero
  the-other (os e) = in-an-abstract-block e

by-its-full-name : (n : ℕ) → n ≤ n
by-its-full-name n = Prim.search ≤-refl
"
    );
    with(&src, |c| {
        let refused = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            m
        };
        let m = refused("nothing-fits");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("No hypothesis and no lemma of the list was found to fit the goal"),
            "{m}"
        );
        let m = refused("a-premise-fails");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("a premise of each was left unproved: `≤-step`"),
            "{m}"
        );
        assert!(
            refused("too-deep").contains("stopped 5 lemmas deep"),
            "{}",
            refused("too-deep")
        );
        let m = refused("nothing-shows-the-middle-term");
        assert!(
            m.contains("A deeper search would find nothing either")
                && m.contains("a premise of each was left unproved: `≤-trans`")
                && m.contains("list the lemma for that premise with its arguments"),
            "{m}"
        );
        refused("over-a-line");
        let (s, k, m) = verdict(c, "data-too");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        let d = (c.decls.iter().find(|d| d.name == "data-too")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.contains("`search` made no use of `≤-refl`")),
            "{:?}",
            d.notes
        );
        assert!(
            refused("many").contains("stopped after 1000 lemmas had fitted"),
            "{}",
            refused("many")
        );
        let m = refused("many-ways");
        assert!(
            m.contains("its count of 1000 was spent: each lemma that fits takes 1")
                && m.contains("takes 10"),
            "{m}"
        );
        const SIGNATURE: &str = "`search` stands in a signature";
        const ABBREV: &str = "`search` stands in the body of an `abbrev`";
        for (n, found) in [
            ("in-a-signature", Some((SIGNATURE, "≤-step n n (≤-refl n)"))),
            ("Box", Some((SIGNATURE, "≤-step n n (≤-refl n)"))),
            ("Rec", Some((SIGNATURE, "≤-step size size (≤-refl size)"))),
            ("in-a-body", None),
            ("in-an-abbrev", Some((ABBREV, "≤-step n n (≤-refl n)"))),
            ("under-an-abbrev", Some((ABBREV, "≤-step n n (≤-refl n)"))),
            (
                "an-abbrevs-signature",
                Some((SIGNATURE, "≤-step n n (≤-refl n)")),
            ),
            ("in-an-abbrev-block", Some((ABBREV, "≤-step"))),
            ("its-twin", None),
            ("in-an-abstract-block", None),
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            let told: Vec<&str> = (d.notes.iter().map(|(_, m)| m.as_str()))
                .filter(|m| m.contains("`search` stands in"))
                .collect();
            match (found, &told[..]) {
                (Some((place, found)), [m]) => {
                    assert!(m.contains(place) && m.contains(found), "{n}: {m}")
                }
                (None, []) => {}
                _ => panic!("{n}: {told:?}"),
            }
        }
        let (s, k, m) = verdict(c, "turned");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "by-its-full-name");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// A hypothesis or a listed term that is a record or a pair is read by its fields, and theirs, where nothing else proves the goal:
/// a field closes a goal and proves a lemma's premise. One that is a function closes a goal of its own type, and is no
/// rule unless it is listed. What is proved without the fields keeps its proof.
#[test]
fn a_records_fields_are_hypotheses_in_a_last_pass() {
    let src = format!(
        "{PRE}
record Earlier : Type 0 where
  i : ℕ
  low : zero ≤ i
  up : (n : ℕ) → i ≤ n → i ≤ suc n

record Later : Type 0 where
  before : Earlier
  j : ℕ
  grew : before.i ≤ j

a-field : (c : Later) → c.before.i ≤ c.j
a-field c = search

a-field-of-a-field : (c : Later) → zero ≤ c.before.i
a-field-of-a-field c = search

a-premise : (c : Later) → suc c.before.i ≤ suc c.j
a-premise c = search ≤-suc

-- a field that is a function: no rule by itself; a rule where it is listed; and it closes a goal of its own type
no-rule-by-itself : (c : Later) → c.before.i ≤ suc c.j
no-rule-by-itself c = search

a-rule-where-it-is-listed : (c : Later) → c.before.i ≤ suc c.j
a-rule-where-it-is-listed c = search c.before.up

a-function-field-closes : (c : Later) → (n : ℕ) → c.before.i ≤ n → c.before.i ≤ suc n
a-function-field-closes c = search

a-pair : (m n : ℕ) → (m ≤ n) × (n ≤ m) → n ≤ m
a-pair m n h = search

a-listed-record : (c : Later) (f : Later → Earlier) → zero ≤ (f c).i
a-listed-record c f = search (f c)

-- the hypothesis, and not the field of the same type
abbrev kept : (c : Later) → c.before.i ≤ c.j → c.before.i ≤ c.j
kept c h = search

it-is-h : (c : Later) (h : c.before.i ≤ c.j) → kept c h ≡ h
it-is-h c h = λ _. h

-- the first search's lemma, and not the field `low`, which is shallower
abbrev by-the-lemma : (c : Later) → zero ≤ c.before.i
by-the-lemma c = search ≤-zero

it-is-the-lemma : (c : Later) → by-the-lemma c ≡ ≤-zero c.before.i
it-is-the-lemma c = λ _. ≤-zero c.before.i

-- a clause that matches is read twice: one proof, the last bound in the text first
data One (A : Type 0) : Type 0 where
  one : A → One A

abbrev twice : (a b : ℕ) → ℕ × (a ≤ b) → One (ℕ × (a ≤ b)) → a ≤ b
twice a b q (one p) = search

it-is-p : (a b : ℕ) (q p : ℕ × (a ≤ b)) → twice a b q (one p) ≡ p.1
it-is-p a b q p = λ _. p.1

-- `refl` closes a premise before a field does
record Loop : Type 0 where
  x : ℕ
  round : x ≡ x
  low : zero ≤ x

data Done : ℕ → Type 0 where
  done : (a : ℕ) → Done a

needs : (a : ℕ) → a ≡ a → zero ≤ a → Done a
needs a _ _ = done a

abbrev by-the-loop : (c : Loop) → Done c.x
by-the-loop c = search needs

it-is-refl : (c : Loop) → by-the-loop c ≡ needs c.x (λ _. c.x) c.low
it-is-refl c = λ _. needs c.x (λ _. c.x) c.low

-- a record that is listed and is a hypothesis too is walked once
listed-and-in-reach : (c : Later) → c.j ≤ c.before.i
listed-and-in-reach c = search c

none : (c : Later) → c.j ≤ c.before.i
none c = search
"
    );
    with(&src, |c| {
        for n in [
            "a-field",
            "a-field-of-a-field",
            "a-premise",
            "a-rule-where-it-is-listed",
            "a-function-field-closes",
            "a-pair",
            "a-listed-record",
            "kept",
            "it-is-h",
            "by-the-lemma",
            "it-is-the-lemma",
            "twice",
            "it-is-p",
            "by-the-loop",
            "it-is-refl",
        ] {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
        }
        let (status, kind, said) = verdict(c, "none");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{said}"
        );
        assert!(data(c, "none").contains(r#""tried":6}"#));
        let (status, kind, _) = verdict(c, "no-rule-by-itself");
        assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
        assert!(data(c, "listed-and-in-reach").contains(r#""tried":6}"#));
        // (no note says that the listed record was of no use)
        let notes: Vec<String> = (c.decls.iter().filter(|d| d.name == "a-listed-record"))
            .flat_map(|d| d.notes.iter().map(|(_, m)| m.to_string()))
            .collect();
        assert!(
            notes.iter().all(|n| !n.contains("made no use of")),
            "{notes:?}"
        );
    });
}

/// What the walk could not look into is told: a definition that does not unfold where the call stands.
#[test]
fn a_seal_that_stops_the_walk_is_named() {
    let src = format!(
        "{PRE}
Both : ℕ → ℕ → Type 0
Both m n = (m ≤ n) × (n ≤ m)

sealed : (m n : ℕ) → Both m n → n ≤ m
sealed m n h = search

opened : (m n : ℕ) → Both m n → n ≤ m
unfolding Both
opened m n h = search
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "opened").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "opened")
        );
        let (status, _, said) = verdict(c, "sealed");
        assert_eq!(status, Status::Rejected, "{said}");
        assert!(
            said.contains(
                "It could not look into what is stated by `Both`, which does not unfold here; what is tried: "
            ),
            "{said}"
        );
    });
}

/// Where to see what the fields say, or to hold them against the goal, takes much computing, the last search breaks off in words, and not at
/// the task's step limit. The size of the bound is held: a call takes no more than a few times its count. What is proved
/// without the fields is not touched. Fields that are functions, and end in what is dear to compute, cost nothing: no field is a rule, so
/// what they end in is never asked for.
#[test]
fn the_search_with_the_fields_breaks_off() {
    let dear = |n: usize, ty: &dyn Fn(String) -> String| -> String {
        (0..n)
            .map(|i| {
                format!(
                    "  f{i} : {}\n",
                    ty(format!("{}many{}", "(suc ".repeat(i), ")".repeat(i)))
                )
            })
            .collect()
    };
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 20
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))

-- a type that is seen only after `n` steps of computing
abbrev After : ℕ → ℕ → Type 0
After zero m = zero ≤ m
After (suc n) m = After n m

record Dear : Type 0 where
  a : ℕ
{}  last : suc zero ≤ suc a

in-the-walk : (c : Dear) → suc zero ≤ suc c.a
in-the-walk c = search

untouched : (c : Dear) → suc zero ≤ suc c.a → suc zero ≤ suc c.a
untouched c h = search

record DearFunctions : Type 0 where
  a : ℕ
{}  last : suc zero ≤ suc a

dear-functions : (c : DearFunctions) → suc (suc zero) ≤ suc c.a
dear-functions c = search

-- The one field is cheap to see and dear to hold against the goal: two numerals that differ at the far end. That one comparison overruns
-- the count, and the search breaks off at the next look. (That is the look before the listed lemma is tried. Were it not there, the one
-- before the field is held against the lemma's premise would do the same: no test tells the two apart.)
data Wrap : ℕ → Type 0 where
  wrap : (n : ℕ) → Wrap n

data Never : ℕ → Type 0 where

by-never : (n : ℕ) → Never n → Wrap n
by-never n _ = wrap n

record DearToCompare : Type 0 where
  w : Wrap (suc many)

before-a-rule : (c : DearToCompare) → Wrap many
before-a-rule c = search by-never
",
        dear(64, &|n| format!("After {n} (suc a)")),
        dear(64, &|n| format!("(m : ℕ) → After {n} (suc m)")),
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "untouched").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "untouched")
        );
        {
            let (status, kind, said) = verdict(c, "dear-functions");
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{said}"
            );
            assert!(data(c, "dear-functions").contains(r#""tried":66}"#));
            let d = (c.decls.iter().find(|d| d.name == "dear-functions")).expect("a report");
            assert!(
                d.steps.elaboration < 100_000,
                "{} steps",
                d.steps.elaboration
            );
        }
        for n in ["in-the-walk", "before-a-rule"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {said}"
            );
            assert!(
                said.contains("The search with them broke off: it may take 1000000 steps"),
                "{n}: {said}"
            );
            assert!(
                !said.contains("lemmas had fitted") && !said.contains("steps of computing"),
                "{n}: {said}"
            );
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(own_steps(d) < 6_000_000, "{n}: {} steps", own_steps(d));
        }
    });
}

/// The work of one call of a tactic has a ceiling in steps. A trial that computes without end in sight ends the call in
/// words, and not the declaration at the task's step limit: the refusal is the call's, names it and its place, and is no "could not
/// tell". The terms that the user wrote inside a call are not the call's work.
#[test]
fn a_call_whose_work_runs_away_breaks_off_in_words() {
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 21
abbrev big : ℕ
big = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))))))))

-- 2 ^ 27
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl big)))))

-- its head form takes as many turns as its argument is large
abbrev spin : ℕ → ℕ
spin zero = suc zero
spin (suc n) = spin n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q (suc n)

data Rm : ℕ → Type 0 where
  rm : (m : ℕ) → Rm m

q-suc : (n : ℕ) → Q (suc n)
q-suc n = q n

-- two premises: only a field closes the first, and the second's goal holds what is dear to compute
step : (m : ℕ) → zero ≤ zero → Q (spin m) → Rm m
step m _ _ = rm m

record Facts : Type 0 where
  low : zero ≤ zero

-- a listed lemma is matched against a goal that computes: reached through a field, and with the field listed
through-a-field : (c : Facts) → Rm many
through-a-field c = search (step, q-suc)

with-the-field-listed : (c : Facts) → Rm many
with-the-field-listed c = search (step, q-suc, c.low)

of-type : (A : Type 0) → A → A
of-type A a = a

-- a call inside a call's text: the inner one breaks off (that it is the one named: `crates/antt/tests/cli_a_call_breaks_off.rs`)
the-inner-call : Q (spin many)
the-inner-call = search (of-type (Q (spin many)) (search q-suc))

-- by clauses, which are read before they are compiled
by-clauses : ℕ → Q (spin many)
by-clauses zero = search q-suc
by-clauses (suc n) = by-clauses n

-- in a block of functions, whose task is another
mutual
  data Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  data Od : Type 0 where
    os : Ev → Od

mutual
  in-a-block : Ev → Q (spin many)
  in-a-block ez = search q-suc
  in-a-block (es o) = the-other o
  the-other : Od → Q (spin many)
  the-other (os e) = in-a-block e

data Ok : ℕ → Type 0 where
  ok : Ok (suc zero)

second : (A : Type 0) → A → Ok (suc zero)
second A a = ok

-- the entry takes many steps to elaborate: it is the user's text, and is not counted
a-dear-entry : Ok (suc zero)
a-dear-entry = search (second (Ok (spin big)) ok)

-- computes to `suc zero`, dearly, and only once its argument is known
abbrev dear : ℕ → ℕ
dear zero = zero
dear (suc n) = spin big

g : ℕ → ℕ
g n = n

-- `ok`'s type waits for the `_`. `rw`'s match settles that, and the comparison is run again in the middle of `rw`'s work: it is the user's text
a-comparison-that-waited : (h : (k : ℕ) → Ok (dear k) → g k ≡ zero) → Rm zero → Rm (g (suc zero))
a-comparison-that-waited h t = rw (h _ ok) t

data Same : ℕ → ℕ → Type 0 where
  same : (n : ℕ) → Same n n

-- stuck on its argument, and cheap once that is known
abbrev cheap : ℕ → ℕ
cheap zero = suc zero
cheap (suc n) = suc zero

both : (k : ℕ) → Ok (cheap k) → Same k zero → (A : Type 0) → A → Ok (suc zero)
both k a s A x = ok

-- The two nest. Inside the entry the first `ok` waits for the `_`; `same zero` settles that, and the comparison is run again and ends. The rest of the
-- entry is still the user's text: the last `ok` computes `spin big`.
a-comparison-that-waited-inside-an-entry : Ok (suc zero)
a-comparison-that-waited-inside-an-entry = search (both _ ok (same zero) (Ok (spin big)) ok)
"
    );
    with(&src, |c| {
        let of = |n: &str| (c.decls.iter().find(|d| d.name == n)).expect("a report");
        for n in [
            "through-a-field",
            "with-the-field-listed",
            "the-inner-call",
            "by-clauses",
            "in-a-block",
        ] {
            let d = of(n);
            let e = d.errors.first().unwrap_or_else(|| panic!("{n}: no error"));
            let said = e.message.finding();
            assert_eq!(
                (d.status, &e.kind),
                (Status::Rejected, &EK::TacticRefused),
                "{n}: {said}"
            );
            assert!(!e.at_a_limit(), "{n}: a refusal, and no \"could not tell\"");
            assert!(
                said.contains("`search` broke off: the call's work took more than 10000000 steps"),
                "{n}: {said}"
            );
            assert!(
                d.steps.elaboration < 40_000_000,
                "{n}: {} steps",
                d.steps.elaboration
            );
            // the report tells the call that broke off, at the bound
            let calls = &d.spent.as_ref().expect("a dear task").tactic_calls;
            let it = calls.first().expect("a row");
            assert_eq!((&*it.tactic, it.steps), ("search", 10_000_000), "{n}");
        }
        // (a call inside a call's text has a row of its own; the outer call is not made)
        let calls = &of("the-inner-call")
            .spent
            .as_ref()
            .expect("as above")
            .tactic_calls;
        let steps: Vec<u64> = calls.iter().map(|c| c.steps).collect();
        assert_eq!(steps, [10_000_000]);
        for n in [
            "a-dear-entry",
            "a-comparison-that-waited",
            "a-comparison-that-waited-inside-an-entry",
        ] {
            let d = of(n);
            assert_eq!(
                d.status,
                Status::Admitted,
                "{n}: {:?}",
                d.errors.first().map(|e| e.message.finding())
            );
            let (all, own) = (d.steps.elaboration + d.steps.kernel, own_steps(d));
            assert!(all > 1_000_000 && own < 10_000, "{n}: {own} of {all} steps");
        }
    });
}

/// A probe whose contents are the call itself fits where the call would. At the compiler's leaf `q` is bound again after the field `p`, so an order by the context's
/// levels would give the two readings of the clause two proofs. (The run that judges a probe reads a copy of the tree in which such
/// contents stand at the probe's own node, which has an entry of its own in the table of orders. In a text the order
/// that a call with no entry falls back on is the same one, so this test does not tell the two apart.)
#[test]
fn a_probe_that_is_a_call_fits_where_the_call_would() {
    let src = format!(
        "{PRE}
data One (A : Type 0) : Type 0 where
  one : A → One A

abbrev probed : (a b : ℕ) → a ≤ b → One (a ≤ b) → a ≤ b
probed a b q (one p) = {{! search !}}
"
    );
    with(&src, |c| {
        let d = (c.decls.iter().find(|d| d.name == "probed")).expect("reported");
        let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
        let [probe] = &probes[..] else {
            panic!("one probe: {:?}", d.goals)
        };
        assert!(probe.fits && probe.error.is_none(), "{probe:?}");
    });
}

const WORDS: &str = "
data W : Type 0 where
  nil : W
  p : ℕ → W → W

data Good : (W → W) → Type 0 where
  base : Good (λ w. w)
  step : (n : ℕ) (f : W → W) → Good f → Good (λ w. p n (f w))
";

/// Whether a refusal of `it` tells of the pass with the matcher's second reading, the verdict on `it`, and its call's own steps.
fn read_beneath(text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    let src = format!("{PRE}{WORDS}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (
            passes_told(d, "under-binders"),
            verdict(&c, "it"),
            own_steps(d),
        )
    })
}

/// The matcher's first reading goes under no binder, so a lemma whose arguments stand only under one is left: `n` and `f` of `step`. Where the
/// other searches find nothing and have left such a lemma, a last one reads under binders too. Lemmas of the list,
/// constructors and hypotheses are all read so, and the premises in their turn.
#[test]
fn what_stands_under_a_binder_is_read_in_a_last_pass() {
    for text in [
        "it : (x y : ℕ) → Good (λ w. p x (p y w))\nit x y = search (base, step)",
        "it : (x y : ℕ) → Good (λ w. p x (p y (p x (p y w))))\nit x y = search (base, step)",
        "it : (G : (W → W) → Type 0) (b : G (λ w. w)) (st : (n : ℕ) (f : W → W) → G f → G (λ w. p n (f w))) (x y : ℕ) → G (λ w. p x (p y w))\nit G b st x y = search",
        // (under a Π)
        "it : (Q : Type 0 → Type 0) (q : (n : ℕ) → Q ((m : ℕ) → n ≤ m)) (x : ℕ) → Q ((m : ℕ) → x ≤ m)\nit Q q x = search",
        // (an argument after a premise is read where a listed term of exactly the premise's type fills that premise)
        "it : (G : (W → W) → Type 0) (B : Type 0) (b : B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B b r x = search (b, r)",
        // (the pass takes no field of a record, but a field that is listed is a listed term)
        "record Kit (B : Type 0) : Type 0 where\n  b : B\n\nit : (G : (W → W) → Type 0) (B : Type 0) (k : Kit B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B k r x = search (k.b, r)",
        // (nothing stands under a binder, or a search before it finds the proof)
        "it : (Q : W → Type 0) (b : Q nil) (st : (n : ℕ) (w : W) → Q w → Q (p n w)) (x y : ℕ) → Q (p x (p y nil))\nit Q b st x y = search",
        "it : (x y : ℕ) → Good (λ w. p x (p y w)) → Good (λ w. p x (p y w))\nit x y h = search (base, step)",
    ] {
        let (_, (status, kind, said), _) = read_beneath(text);
        assert_eq!(status, Status::Admitted, "{text}: {kind:?} {said}");
    }
}

/// The proof that the pass finds is the one that one would write, and it is shown where others read it.
#[test]
fn the_proof_found_under_a_binder_is_shown() {
    let src = format!(
        "{PRE}{WORDS}
abbrev shown : (x y : ℕ) → Good (λ w. p x (p y w))
shown x y = search (base, step)

by-hand : (x y : ℕ) → shown x y ≡ step x (λ w. p y w) (step y (λ w. w) base)
by-hand x y = λ i. shown x y
"
    );
    with(&src, |c| {
        for n in ["shown", "by-hand"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
        }
        let d = (c.decls.iter().find(|d| d.name == "shown")).expect("a report");
        let notes: Vec<String> = d.notes.iter().map(|(_, m)| m.to_string()).collect();
        assert!(
            notes.iter().any(|n| {
                n.contains("`step x (λ x'. p y x') (step y (λ x'. x') base)`")
                    && n.contains("write that term in place of the call of `search`")
            }),
            "{notes:?}"
        );
    });
}

/// What the pass refuses, and what it says. A call that fails pays for the search only if a lemma was left for want of an argument under a
/// binder. The bounds are the other searches': five deep.
#[test]
fn what_the_pass_under_binders_refuses() {
    // (no base: every way is tried, by this reading too, and the lemma that fits by it is named)
    let (made, (status, kind, said), _) =
        read_beneath("it : (x y : ℕ) → Good (λ w. p x (p y w))\nit x y = search step");
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(
        said.contains("A deeper search would find nothing either")
            && said.contains("a premise of each was left unproved: `step`"),
        "{said}"
    );
    // (six words want six lemmas and the base)
    let (made, (status, _, said), _) = read_beneath(
        "it : (x : ℕ) → Good (λ w. p x (p x (p x (p x (p x (p x w))))))\nit x = search (base, step)",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
    assert!(said.contains("It stopped 5 lemmas deep"), "{said}");
    // (no binder anywhere: no pass, and no word of one)
    let (made, (status, _, said), _) = read_beneath(
        "it : (Q : W → Type 0) (st : (n : ℕ) (w : W) → Q w → Q (p n w)) (x : ℕ) → Q (p x nil)\nit Q st x = search",
    );
    assert_eq!((made, status), (0, Status::Rejected), "{said}");
    assert!(!said.contains("under binders"), "{said}");
    // (A proof that needs a field and a reading under a binder is not found, and the refusal says what to do.)
    let (made, (status, _, said), _) = read_beneath(
        "record Kit (B : Type 0) : Type 0 where\n  b : B\n\nit : (G : (W → W) → Type 0) (B : Type 0) (k : Kit B) (r : B → (n : ℕ) → G (λ w. p n w)) (x : ℕ) → G (λ w. p x w)\nit G B k r x = search (k, r)",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
    assert!(
        said.contains(
            "under binders takes no field: list the field that is meant; what is tried: "
        ),
        "{said}"
    );
    // (What the reading notes is only proposed. Here it notes `f := λ w. w` for a lemma that says something else of `f`, and conversion refuses it.)
    let (made, (status, _, said), _) = read_beneath(
        "it : (G : (W → W) → Type 0) (st : (n : ℕ) (f : W → W) → G (λ w. p n (f (f w)))) (x y : ℕ) → G (λ w. p x (p y w))\nit G st x y = search",
    );
    assert_eq!((made, status), (1, Status::Rejected), "{said}");
}

/// A lemma's level may show only in the type of something under a binder: `ℓ'` of `→-prop`. Its conclusion stands at `ℓ ⊔ ℓ'`, which the matcher does not read, and
/// `B : Type ℓ'` stands under the binder of `A → B`. The search under binders finds `B` and reads the level from its type. Without that the lemma is not fitted,
/// though its copy at `Type 0` is. A level that a listed law record has settled stands against one that is read so: `with-a-law`'s `ℓ` is that of `M₀`, so the lemma does
/// not fit `B : Type 1`, and the next lemma, or the next record, is taken.
#[test]
fn a_level_that_only_what_stands_under_a_binder_tells_is_found() {
    let src = format!(
        "{PRE}
abbrev IsProp {{ℓ}} : Type ℓ → Type ℓ
IsProp A = (x y : A) → x ≡ y

→-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} → IsProp B → IsProp (A → B)
→-prop p f g = λ i x. p (f x) (g x) i

Π-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : A → Type ℓ'}} → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
Π-prop p f g = λ i x. p x (f x) (g x) i

×-prop {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} → IsProp A → IsProp B → IsProp (A × B)
×-prop p q x y = λ i. (p x.0 y.0 i, q x.1 y.1 i)

arrow : (A B : Type 0) → IsProp B → IsProp (A → B)
arrow A B p = search →-prop

pi : (A : Type 0) (B : A → Type 0) → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
pi A B p = search Π-prop

times : (A B : Type 0) → IsProp A → IsProp B → IsProp (A × B)
times A B p q = search ×-prop

at-two-levels : (A : Type 0) (B : Type 1) → IsProp B → IsProp (A → B)
at-two-levels A B p = search →-prop

at-open-levels {{ℓ ℓ'}} : (A : Type ℓ) (B : Type ℓ') → IsProp B → IsProp (A → B)
at-open-levels A B p = search →-prop

nested : (A B C : Type 0) → IsProp C → IsProp (A → B → C)
nested A B C p = search →-prop

no-premise : (A B : Type 0) → IsProp (A → B)
no-premise A B = search →-prop

data One : Type 0 where
  one : One

record Mag {{ℓ}} (A : Type ℓ) : Type ℓ where
  op : A → A → A

with-a-law {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ}} {{C : Type ℓ'}} → (M : Mag A) → IsProp C → IsProp (ℕ → B → C)
with-a-law M p f g = λ i n b. p (f n b) (g n b) i

other : {{B : Type 1}} {{C : Type 0}} → One → IsProp C → IsProp (ℕ → B → C)
other _ p f g = λ i n b. p (f n b) (g n b) i

the-law-is-at-another-level : (M₀ : Mag ℕ) (B : Type 1) (C : Type 0) → IsProp C → IsProp (ℕ → B → C)
the-law-is-at-another-level M₀ B C p = search (with-a-law, M₀)

the-second-law-fits : (X : Type 1) (M₀ : Mag ℕ) (M₁ : Mag X) (B : Type 1) (C : Type 0) → IsProp C → IsProp (ℕ → B → C)
the-second-law-fits X M₀ M₁ B C p = search (with-a-law, M₀, M₁)

the-next-lemma-is-taken : (M₀ : Mag ℕ) (B : Type 1) (C : Type 0) → IsProp C → One → IsProp (ℕ → B → C)
the-next-lemma-is-taken M₀ B C p u = search (with-a-law, other, M₀)
"
    );
    with(&src, |c| {
        for n in [
            "arrow",
            "pi",
            "times",
            "at-two-levels",
            "at-open-levels",
            "nested",
            "the-second-law-fits",
            "the-next-lemma-is-taken",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for n in ["no-premise", "the-law-is-at-another-level"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
        }
    });
}

/// A goal that computes to a record type with no field is closed before the list's names are read; a term in the list is still elaborated.
#[test]
fn a_goal_with_one_element_needs_no_list() {
    let src = format!(
        "{PRE}
abbrev Is : ℕ → Type 0\nIs zero = Unit\nIs (suc n) = zero ≤ n

bare : Is zero\nbare = search

listed : Is zero\nlisted = search (≤-step, ≤-refl, ≤-trans, s≤)

a-term : Is zero\na-term = search (≤-step ≤-step)

at-0 : Is zero\nat-0 = search depth 0
"
    );
    with(&src, |c| {
        let row = |n: &str| (c.decls.iter().find(|d| d.name == n)).expect("a report");
        assert_eq!(row("listed").status, Status::Admitted);
        assert_eq!(
            row("listed").steps.elaboration,
            row("bare").steps.elaboration
        );
        assert_eq!(row("a-term").status, Status::Rejected);
        assert_eq!(row("at-0").status, Status::Rejected);
    });
}

/// A call gives `search`'s two bounds after its list, each by a word and a numeral, in any order. One that it does not give has its default:
/// five lemmas deep, 1,000 lemmas that fit. The words are names everywhere else.
#[test]
fn a_call_gives_its_bounds() {
    let src = format!(
        "{PRE}
six-deep : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
six-deep k = search (≤-step, ≤-refl)

with-depth : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
with-depth k = search (≤-step, ≤-refl) depth 6

both : (k : ℕ) → k ≤ suc (suc (suc (suc (suc k))))
both k = search (≤-step, ≤-refl) fits 50 depth 6

too-shallow : (k : ℕ) → k ≤ suc (suc k)
too-shallow k = search (≤-step, ≤-refl) depth 2

too-few-fits : (k : ℕ) → k ≤ suc (suc k)
too-few-fits k = search (≤-step, ≤-refl) fits 1

one-deep : (k : ℕ) → k ≤ suc (suc k)
one-deep k = search (≤-step, ≤-refl) depth 1

none-applied : (k : ℕ) → k ≤ k
none-applied k = search ≤-refl depth 0

by-a-hypothesis-alone : (m n : ℕ) → m ≤ n → m ≤ n
by-a-hypothesis-alone m n h = search ≤-refl depth 0

no-list : (m n : ℕ) → m ≤ n → m ≤ n
no-list m n h = search depth 1

a-lemma-of-that-name : (depth : (n : ℕ) → n ≤ n) (k : ℕ) → k ≤ k
a-lemma-of-that-name depth k = search depth

and-the-option : (depth : (n : ℕ) → n ≤ n) (k : ℕ) → k ≤ k
and-the-option depth k = search depth depth 1

an-argument : (f : zero ≤ zero → ℕ) → ℕ
an-argument f = f (search ≤-refl depth 1)

twice : (k : ℕ) → k ≤ k
twice k = search ≤-refl depth 1 depth 2

loops : (P Q : Type 0) → (P → Q) → (Q → P) → P
loops P Q f g = search depth 100000000 fits 100000000

options-first : (k : ℕ) → k ≤ k
options-first k = search depth 1 fits 2 ≤-refl

under-an-untyped-let : (k : ℕ) → k ≤ k
under-an-untyped-let k = let x = search depth 1 in x

under-a-projection : (k : ℕ) → ℕ
under-a-projection k = (search depth 1).0

no-numeral : (k n : ℕ) → k ≤ k
no-numeral k n = search ≤-refl depth n

no-numeral-and-no-list : (k n : ℕ) → k ≤ k
no-numeral-and-no-list k n = search depth n
"
    );
    with(&src, |c| {
        for n in [
            "with-depth",
            "both",
            "by-a-hypothesis-alone",
            "no-list",
            "a-lemma-of-that-name",
            "and-the-option",
            "an-argument",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        for (n, says) in [
            ("six-deep", "It stopped 5 lemmas deep"),
            ("too-shallow", "It stopped 2 lemmas deep"),
            ("too-few-fits", "It stopped after 1 lemma had fitted"),
            ("one-deep", "It stopped 1 lemma deep"),
            (
                "none-applied",
                "These fit the goal, and were not applied: `≤-refl`",
            ),
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::NoProofFound)),
                "{n}: {m}"
            );
            assert!(m.contains(says), "{n}: {m}");
        }
        let (s, _, m) = verdict(c, "twice");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("is given its option `depth` twice"), "{m}");
        // Two slips, each told what an option wants.
        let whole = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert_eq!(d.status, Status::Rejected, "{n}");
            d.errors[0].message.to_string()
        };
        let m = whole("options-first");
        assert!(
            m.contains(
                "An option ends its call: nothing after `depth 1 fits 2` belongs to the call"
            ) && m.contains("write it before them, `search L depth 1 fits 2`"),
            "{m}"
        );
        for n in ["under-an-untyped-let", "under-a-projection"] {
            let m = whole(n);
            assert!(
                m.contains("bind the call with a typed `let x : T = search depth 1 in …`"),
                "{n}: {m}"
            );
        }
        let remark = "`depth` is not in scope. (As an option of `search`, `depth` wants a numeral after it: `depth 7`.)";
        for n in ["no-numeral", "no-numeral-and-no-list"] {
            let (s, _, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{m}");
            assert!(m.contains(remark), "{n}: {m}");
        }
        // (no bound of its own is left: the call's count of steps ends it, with a refusal)
        let (s, k, m) = verdict(c, "loops");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TacticRefused)), "{m}");
    });
}

#[test]
fn a_nest_of_function_types_is_searched_once_more_with_each_lemma_fitted_once() {
    let arrows = "W → ".repeat(12);
    let text = format!(
        "abbrev IsProp : Type 0 → Type 0
IsProp A = (x y : A) → x ≡ y

Π-prop : {{A : Type 0}} {{B : A → Type 0}} → ((x : A) → IsProp (B x)) → IsProp ((x : A) → B x)
Π-prop h f g = λ i x. h x (f x) (g x) i

it : (B : Type 0) → IsProp (B × B) → IsProp ({arrows}B × B)
it B b = search Π-prop depth 16"
    );
    // (An element of a function type that ends in `B` serves no goal that ends in a path. So too with a pair type, a variable that
    // the search has entered, a field of a variable, and an axiom.)
    let more = "record S : Type 1 where\n  T : Type 0\n\naxiom Ax : Type 0\n\n";
    for text in [
        text.replace("B × B", "B"),
        text.clone(),
        text.replace("B × B", "B").replace("it B b =", "it ="),
        (text.replace("(B : Type 0)", "(B : S)")).replace("B × B", "B.T"),
        text.replace("B × B", "Ax"),
        text.replace("B × B", "W"),
        (text.replace("0) → IsProp (B", "0) → (B × B → W) → IsProp (B"))
            .replace("it B b", "it B k b"),
    ] {
        let (_, (status, _, said), steps) = read_beneath(&format!("{more}{text}"));
        assert!(
            status == Status::Admitted && steps < 50_000,
            "{steps} steps: {said}\n{text}"
        );
    }
    // (what was entered does serve a premise that ends as it does)
    for ty in ["(W × W)", "(Type 0)", "Ax"] {
        let (_, (status, _, said), _) = read_beneath(&format!(
            "{more}data D : {ty} → Type 1 where\n  d : (x : {ty}) → D x

by : {ty} → (x : {ty}) → D x
by _ x = d x

it : (x : {ty}) → D x
it = search by"
        ));
        assert_eq!(status, Status::Admitted, "{ty}: {said}");
    }
    // (or one of a hypothesis that is entered later)
    let (_, (status, _, said), _) = read_beneath(
        "it : (B : Type 0) → (((W → B) → B) → (x y : W) → x ≡ y) → (x y : W) → x ≡ y
it B k = search",
    );
    assert_eq!(status, Status::Admitted, "{said}");
    // (an element of `W` does, by `from`)
    let (_, (status, _, said), _) = read_beneath(
        "data C : Type 0 where\n  c : W → C

data D : W → Type 0 where\n  d : (x : W) → D x

by : C → (x : W) → D x
by _ x = d x

from : W → C
from w = c w

it : (x : W) → D x
it = search (by, from)",
    );
    assert_eq!(status, Status::Admitted, "{said}");
    // (a face is not entered to see what a type ends in)
    let (_, (_, kind, said), _) = read_beneath(
        "data C : Type 0 where\n\nby : ([ 0 = 1 ] → ℕ) → C → W → C\nby _ c _ = c\n\nit : W → C\nit = search by",
    );
    assert_eq!(kind, Some(EK::NoProofFound), "{said}");
    // (a type along a path may come to anything, so the first pass meets its bound, and the second try proves it)
    let text = (text.replace("(B : Type 0)", "(B : W ≡ W) (i : 𝕀)")).replace("B × B", "B i");
    let text = text.replace("it B b", "it B i b");
    let (_, (status, _, said), steps) = read_beneath(&text);
    assert_eq!(status, Status::Admitted, "{said}");
    assert!((50_000..1_500_000).contains(&steps), "{steps} steps");
    // (the call's ceiling falls inside the second try: the refusal stands)
    let (_, (_, kind, said), _) = read_beneath(&format!("{text} steps {}", steps - 100));
    assert_eq!(kind, Some(EK::NoProofFound), "{said}");
}

/// The pass takes at most 1,000,000 steps, a count that is looked at before each lemma is tried. Here the first lemma's trial
/// counts down from 2 ^ 20 under the binder, which overruns the count, and the search breaks off at the next look. The refusal says so, and
/// does not read under binders again to say which lemmas fit.
#[test]
fn the_pass_under_binders_breaks_off() {
    let (made, (status, kind, said), steps) = read_beneath(
        "abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))

abbrev slow : ℕ → ℕ → ℕ
slow zero m = m
slow (suc n) m = slow n m

it : (G : (W → W) → Type 0) (s1 : (f : W → W) → G f → G (λ w. p (slow many zero) (f w)))
  (s2 : (f : W → W) → G f → G (λ w. p (slow many (suc (suc zero))) (f w))) → G (λ w. p (suc zero) w)
it G s1 s2 = search",
    );
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(
        said.contains(
            "which reads what stands under binders too, broke off: it may take 1000000 steps"
        ) && said.contains("No hypothesis fits the goal as it stands"),
        "{said}"
    );
    assert!(steps < 8_000_000, "{steps} steps");
}

/// The refusal after the pass says which lemmas fit by the second reading too. It holds no premise against a field of a record: here each of 64
/// fields is dear to compare with the lemma's premise, and the refusal stays cheap.
#[test]
fn the_refusal_after_the_pass_under_binders_asks_nothing_of_the_fields() {
    let fields: String = (0..64)
        .map(|i| {
            format!(
                "  f{i} : Wr2 (suc {}many{})\n",
                "(suc ".repeat(i),
                ")".repeat(i)
            )
        })
        .collect();
    let (made, (status, kind, said), steps) = read_beneath(&format!(
        "abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))

data Wr : ℕ → (W → W) → Type 0 where
  wr : (n : ℕ) (f : W → W) → Wr n f

data Wr2 : ℕ → Type 0 where
  wr2 : (n : ℕ) → Wr2 n

record Many : Type 0 where
{fields}
by-wr2 : (n m : ℕ) (f : W → W) → Wr2 n → Wr n (λ w. p m (f w))
by-wr2 n m f _ = wr n (λ w. p m (f w))

it : (c : Many) → Wr many (λ w. p zero w)
it c = search by-wr2"
    ));
    assert_eq!(
        (made, status, kind),
        (1, Status::Rejected, Some(EK::NoProofFound)),
        "{said}"
    );
    assert!(steps < 100_000, "{steps} steps");
}

/// A listed term that fills a lemma's premise as the lemma is fitted, which for `search` happens only in the pass under binders, is shown as it is written in the
/// list, like one that closes a premise later. Here it is a recursive call, which reads back to an induction hypothesis that no
/// text can name. The second text is the same with nothing under a binder.
#[test]
fn a_listed_term_that_fills_a_premise_at_once_is_shown_as_it_is_written() {
    let src = format!(
        "{PRE}{WORDS}
data Gd : ℕ → (W → W) → Type 0 where
  g0 : Gd zero (λ w. p zero w)
  gr : (k : ℕ) → Gd k (λ w. p k w) → (n : ℕ) → Gd (suc k) (λ w. p n w)

abbrev under : (k : ℕ) → Gd k (λ w. p k w)
under zero = g0
under (suc k) = search (under k, gr)

data Gf : ℕ → ℕ → Type 0 where
  f0 : Gf zero zero
  fr : (k : ℕ) → Gf k k → (n : ℕ) → Gf (suc k) n

abbrev plain : (k : ℕ) → Gf k k
plain zero = f0
plain (suc k) = search (plain k, fr)

-- what the first note shows, in the call's place
abbrev by-hand : (k : ℕ) → Gd k (λ w. p k w)
by-hand zero = g0
by-hand (suc k) = gr k (by-hand k) (suc k)
"
    );
    with(&src, |c| {
        for (n, shown) in [
            ("under", "`gr k (under k) (suc k)`"),
            ("plain", "`fr k (plain k) (suc k)`"),
        ] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            let notes: Vec<String> = d.notes.iter().map(|(_, m)| m.to_string()).collect();
            assert!(
                notes.iter().any(|m| {
                    m.contains(shown)
                        && m.contains("write that term in place of the call of `search`")
                }),
                "{n}: {notes:?}"
            );
        }
        assert_eq!(
            verdict(c, "by-hand").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "by-hand")
        );
    });
}

#[test]
fn no_written_form_is_kept_of_a_side_conditions_proof() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

grow : T → T
grow t = node t t

data Gu : ℕ → ℕ → Type 0 where
  ur : (k : ℕ) → T → (n : ℕ) → Gu (suc k) n

by-a-variable : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (K N : ℕ) → c K N ≡ d K N
by-a-variable c d e K N =
  let b0 : T = leaf in
{lets}  simp (e, ur, b20)

by-a-call : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (K N : ℕ) → c K N ≡ d K N
by-a-call c d e K N =
  let b0 : T = leaf in
{lets}  simp (e, ur, grow b20)

-- the rule is a hypothesis: each given is then asked whether it is that hypothesis
by-a-hypothesis : (c d : ℕ → ℕ → ℕ) (e : (k n : ℕ) → Gu (suc k) n → c k n ≡ d k n) (ur' : (k : ℕ) → T → (n : ℕ) → Gu (suc k) n) (K N : ℕ) → c K N ≡ d K N
by-a-hypothesis c d e ur' K N =
  let b0 : T = leaf in
{lets}  simp (e, ur', grow b20)
"
    );
    with(&src, |c| {
        for n in ["by-a-variable", "by-a-call", "by-a-hypothesis"] {
            assert_eq!(verdict(c, n).0, Status::Admitted, "{:?}", verdict(c, n));
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(
                d.steps.elaboration < 50_000,
                "{n}: {} steps",
                d.steps.elaboration
            );
        }
    });
}

/// A hypothesis that a `let` bound is tried as a rule by its variable, and its value is not read back to see that it is no variable: here the value is a λ
/// over a graph of some twenty nodes, a tree of 2 ^ 20 leaves. The hypothesis is only tried: the proof is `h zero x`.
#[test]
fn a_hypothesis_that_is_tried_as_a_rule_is_not_read_back() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data P : ℕ → Type 0 where
  mkP : (n : ℕ) → P n

data Q : ℕ → Type 0 where
  mkQ : (n : ℕ) → Q n

data U : ℕ → Type 0 where
  mkU : (n : ℕ) → U n

use-it : T → (n : ℕ) → U n
use-it _ n = mkU n

it : (h : (n : ℕ) → P n → Q n) (x : P zero) → Q zero
it h x =
  let b0 : T = leaf in
{lets}  let g : (n : ℕ) → P n → U n = λ n p. use-it b20 n in
  search
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "it").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "it")
        );
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        assert!(
            d.steps.elaboration < 50_000,
            "{} steps",
            d.steps.elaboration
        );
    });
}

/// `search` writes no tree of a goal whose parts are shared, nor of its proof: the goal that it asks whether it is determined, the proof of a goal that it
/// entered, and the proof that it hands back are written with their sharing kept. Here the goal is a `Π` over a graph of some twenty
/// nodes, a tree of 2 ^ 20 leaves, shared through a variable's calls and through a constructor's. The kernel gets `let`s, so its steps stay small too.
#[test]
fn a_goal_whose_parts_are_shared_is_proved_with_no_tree() {
    let lets: String = (1..=20)
        .map(|i| format!("  let b{i} : T = nd b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data Of : T → Type 0 where
  mkOf : (t : T) → Of t

through-calls : (nd : T → T → T) (h : (t : T) → Of t) → ℕ → ℕ
through-calls nd h =
  let b0 : T = leaf in
{lets}  let q : ℕ → Of b20 = search in
  λ x. x

through-constructors : (h : (t : T) → Of t) → ℕ → ℕ
through-constructors h =
  let nd : T → T → T = node in
  let b0 : T = leaf in
{lets}  let q : ℕ → Of b20 = search in
  λ x. x
"
    );
    with(&src, |c| {
        for n in ["through-calls", "through-constructors"] {
            assert_eq!(
                verdict(c, n).0,
                Status::Admitted,
                "{n}: {:?}",
                verdict(c, n)
            );
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(
                d.steps.elaboration < 50_000 && d.steps.kernel < 50_000,
                "{n}: {} and {} steps",
                d.steps.elaboration,
                d.steps.kernel
            );
        }
    });
}

/// A level and a blank are open in the goal, and what follows the call settles both. The goal as it is read with its sharing kept shows the level first, whose
/// refusal would be final; its tree shows the blank first, and that refusal waits. So the tree is asked after all, and the call waits.
#[test]
fn a_goal_that_holds_a_level_and_a_blank_waits() {
    let lets: String = (1..=12)
        .map(|i| format!("  let b{i} : T = node b{} b{} in\n", i - 1, i - 1))
        .collect();
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

data Of : T → Type 0 where
  mkOf : (t : T) → Of t

data Same (x : T) : T → Type 0 where
  same : Same x x

lv {{ℓ}} : T
lv = leaf

decided : (v w g : T) → Of g → Same v (lv {{0}}) → Same w leaf → ℕ
decided v w g x e1 e2 = zero

it : (h : (t : T) → Of t) → ℕ
it h =
  let p : T = _ in
  let v : T = lv in
  let b0 : T = p in
{lets}  let g : T = node (node v leaf) (node b12 b12) in
  decided v p g (search) same same
"
    );
    with(&src, |c| {
        assert_eq!(
            verdict(c, "it").0,
            Status::Admitted,
            "{:?}",
            verdict(c, "it")
        );
    });
}

/// An argument of a lemma that the goal does not show is taken from a field of a record, or a component of a tuple, as it is from a hypothesis
/// (the goals are those that were asked for). Here `lt-length`'s `n` is shown by its premise `length xs ≡ n` alone. A field that is a function is
/// still no rule, and the refusal says how to list it. The two false goals stay refused.
#[test]
fn an_unknown_is_taken_from_a_field() {
    let src = format!(
        "{PRE}
data List (X : Type 0) : Type 0 where
  nil : List X
  cons : X → List X → List X

length : {{X : Type 0}} → List X → ℕ
length nil = zero
length (cons _ xs) = suc (length xs)

infix 4 ◌<◌
data ◌<◌ : ℕ → ℕ → Type 0 where
  z<s : (n : ℕ) → zero < suc n
  s<s : (m n : ℕ) → m < n → suc m < suc n

abbrev one : ℕ
one = suc zero

abbrev two : ℕ
two = suc (suc zero)

lt-length : {{X : Type 0}} (xs : List X) (i n : ℕ) → length xs ≡ n → i < n → i < length xs
lt-length xs i n e h = coe 1 0 (j. i < e j) h

a-hypothesis : (xs : List ℕ) → length xs ≡ two → zero < length xs
a-hypothesis xs h = search (z<s, s<s, lt-length)

false-by-a-hypothesis : (xs : List ℕ) → length xs ≡ two → two < length xs
false-by-a-hypothesis xs h = search (z<s, s<s, lt-length)

record Len (xs : List ℕ) : Type 0 where
  len : length xs ≡ two

a-field : (xs : List ℕ) → Len xs → one < length xs
a-field xs c = search (z<s, s<s, lt-length)

record Deep (xs : List ℕ) : Type 0 where
  given : Len xs

two-records-deep : (xs : List ℕ) → Deep xs → one < length xs
two-records-deep xs c = search (z<s, s<s, lt-length)

a-component : (xs : List ℕ) → ℕ × (length xs ≡ two) → one < length xs
a-component xs g = search (z<s, s<s, lt-length)

two-pairs-deep : (xs : List ℕ) → (ℕ × (length xs ≡ two)) × (ℕ × ℕ) → one < length xs
two-pairs-deep xs g = search (z<s, s<s, lt-length)

record Lent (xs : List ℕ) : Type 0 where
  lent : (ℕ × (length xs ≡ two)) × (ℕ × ℕ)

a-tuple-in-a-field : (xs : List ℕ) → Lent xs → one < length xs
a-tuple-in-a-field xs c = search (z<s, s<s, lt-length)

false-by-a-field : (xs : List ℕ) → Len xs → two < length xs
false-by-a-field xs c = search (z<s, s<s, lt-length)

record Within (xs : List ℕ) : Type 0 where
  within : (i : ℕ) → i < two → i < length xs

a-function : (xs : List ℕ) → Within xs → one < length xs
a-function xs c = search (z<s, s<s, lt-length)

a-function-listed : (xs : List ℕ) → Within xs → one < length xs
a-function-listed xs c = search (z<s, s<s, c.within)

listed-and-still-refused : (xs : List ℕ) → Within xs → two < length xs
listed-and-still-refused xs c = search (z<s, s<s, c.within)

record Two (xs : List ℕ) : Type 0 where
  within : (i : ℕ) → i < two → i < length xs
  beyond : (i : ℕ) → two < i → length xs < i

one-of-two-listed : (xs : List ℕ) → Two xs → two < length xs
one-of-two-listed xs c = search (z<s, s<s, c.within)

data Pp : Type 0 where
  pp : Pp

data Goal : List ℕ → Type 0 where
  goal : (xs : List ℕ) → Goal xs

record Both (xs : List ℕ) : Type 0 where
  kp : Pp
  klen : length xs ≡ two
