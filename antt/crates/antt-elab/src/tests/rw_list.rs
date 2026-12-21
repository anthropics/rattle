// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw L t` with a list, bare lemmas, `← e` and givens, and `rw L at h` (spec §4.13), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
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

fn admitted(c: &Checked, n: &str) {
    let (s, k, m) = verdict(c, n);
    assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
}

const PRE: &str = "\
data ℕ : Type 0 where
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

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)
";

/// Three places where two terms that must be one can differ in type; each is refused in plain words here, not as an internal error:
/// - `by-rw`, `by-simp`: a variable that the equation's side shows twice, met as `p : Rr × Rr` and again at `(d0 , d0) : D × D`.
/// - `under`: the same under a λ.
/// - `hetero`: a side condition that is a path over a line of types from `Rr` to `D`, whose two ends are asked to be one term.
#[test]
fn two_terms_of_two_types_are_not_put_to_typed_conversion() {
    let src = "\
data D : Type 0 where
  d0 : D

record Rr : Type 0 where
  fld : D

mod _ (Pr : Type 0) (u w : Pr) (r : Rr)
    (two : (S : Type 0) → S → (T : Type 0) → T → Pr)
    (h : (A : Type 0) (x : A × A) → (i : 𝕀) → Pr [ i = 0 ↦ two (A × A) x (A × A) x | i = 1 ↦ two (A × A) x (A × A) x ])
    (g : (A : Type 0) (x : A × A) → (i : 𝕀) → Pr [ i = 0 ↦ two (D → A × A) (λ _. x) (D → A × A) (λ _. x) | i = 1 ↦ w ])
    (L : (i : 𝕀) → Type 0 [ i = 0 ↦ Rr | i = 1 ↦ D ])
    (e : ((i : 𝕀) → L i [ i = 0 ↦ r | i = 1 ↦ d0 ]) → (i : 𝕀) → Pr [ i = 0 ↦ u | i = 1 ↦ w ])
    (Q : Pr → Type 0) (p : Rr × Rr) (q : Q w) where

  by-rw : Q (two (Rr × Rr) p (D × D) (d0 , d0))
  by-rw = rw h ?

  by-simp : Q (two (Rr × Rr) p (D × D) (d0 , d0))
  by-simp = simp h ?

  under : Q (two (D → Rr × Rr) (λ _. p) (D → D × D) (λ _. (d0 , d0)))
  under = simp g q

  hetero : Q u
  hetero = simp e q
";
    with(src, |c| {
        for n in ["by-rw", "by-simp", "under", "hetero"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
        }
    });
}

/// A lemma's arguments are read off the goal: all of them, the last ones, or the ones left blank.
#[test]
fn the_arguments_of_a_lemma_are_found_in_the_goal() {
    let src = format!(
        "{PRE}
abbrev bare : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
bare f k = rw +-zero refl

abbrev partly : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc n) ≡ f (suc (k + n))
partly f k n = rw (+-suc k) refl

abbrev blank : (f : ℕ → ℕ) (k n : ℕ) → f (k + suc n) ≡ f (suc (k + n))
blank f k n = rw (+-suc _ n) refl
"
    );
    with(&src, |c| {
        admitted(c, "bare");
        admitted(c, "partly");
        admitted(c, "blank");
    });
}

/// In a face of a constructor that has a recursive field `rw` finds the arguments of its equation as it does anywhere.
#[test]
fn an_argument_that_is_not_written_is_found_in_a_boundary_beside_a_recursive_field() {
    let declared = |name: &str, proof: &str| {
        format!(
            "
data {name} : Type 0 where
  pt{name} : (k : ℕ) → P k → {name}
  seg{name} : (r : {name}) (k : ℕ) (i : 𝕀) → {name}
        [ i = 0 ↦ pt{name} (k + zero) ({proof}) | i = 1 ↦ pt{name} (k + zero) ({proof}) ]
"
        )
    };
    let src = format!(
        "{PRE}
data P : ℕ → Type 0 where
  mkP : (n : ℕ) → P n
{}{}{}",
        declared("Bare", "rw +-zero (mkP k)"),
        declared("Written", "rw (+-zero k) (mkP k)"),
        declared("Simp", "simp +-zero (mkP k)"),
    );
    with(&src, |c| {
        admitted(c, "Bare");
        admitted(c, "Written");
        admitted(c, "Simp");
    });
}

/// The second equation meets the goal that the first has left: only `+-suc` brings `k + zero` about, so the
/// other order finds no instance. A recursive call stands in the list like any equation.
#[test]
fn the_equations_of_a_list_apply_in_the_order_written() {
    let src = format!(
        "{PRE}
abbrev ordered : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
ordered f k = rw (+-suc, +-zero) refl

abbrev reversed : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
reversed f k = rw (+-zero, +-suc) refl

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = rw +-zero refl
+-comm (suc k) n = rw (+-suc, +-comm k n) refl
"
    );
    with(&src, |c| {
        admitted(c, "ordered");
        admitted(c, "+-comm");
        let (s, k, m) = verdict(c, "reversed");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// `← e` looks for `e`'s right side. A side that is a bare variable fits everything, and is refused.
#[test]
fn an_arrow_takes_an_equation_the_other_way() {
    let src = format!(
        "{PRE}
abbrev back : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n)) ≡ f (k + suc n)
back f k n = rw (← +-suc) refl

abbrev anything : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)
anything f k = rw (← +-zero) refl
"
    );
    with(&src, |c| {
        admitted(c, "back");
        let (s, k, m) = verdict(c, "anything");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("is a bare variable, which every part of the goal fits"),
            "{m}"
        );
    });
}

/// `←` is no reserved word. It names a function here, and at the head of a list's entry it is still the marker. First in a bracket, where bare it would begin a
/// nested action, the name is written `«←»`.
#[test]
fn the_arrow_is_a_name_everywhere_but_at_the_head_of_an_entry() {
    let src = format!(
        "{PRE}
abbrev ← : ℕ → ℕ
← n = n

abbrev named : (k : ℕ) → ← k ≡ k
named k = refl

abbrev marker : (f : ℕ → ℕ) (k n : ℕ) → f («←» (suc (k + n))) ≡ f (k + suc n)
marker f k n = rw (← +-suc) refl
"
    );
    with(&src, |c| {
        admitted(c, "named");
        admitted(c, "marker");
    });
}

/// As a tactic's list `(← e)` is one entry with the mark, in a statement of a `do` block too. A nested action is refused in a tactic's call,
/// as the term after the list, inside an entry, and in the scrutinee of an `elim` there.
#[test]
fn in_a_tactics_call_an_arrow_first_in_brackets_is_the_mark() {
    let src = format!(
        "{PRE}
abbrev ◌>>=◌ : {{A B : Type 0}} → A → (A → B) → B
◌>>=◌ a f = f a

abbrev marked : (k n : ℕ) → suc (k + n) ≡ k + suc n
marked k n = do rw (← +-suc) refl

abbrev after-the-list : (k n : ℕ) → k + suc n ≡ k + suc n → suc (k + n) ≡ k + suc n
after-the-list k n e = do rw (← +-suc) (← e)

abbrev in-an-entry : (k n : ℕ) → (ℕ → k + suc n ≡ suc (k + n)) → suc (k + n) ≡ k + suc n
in-an-entry k n e = do rw (← e (← n), +-suc) refl

abbrev in-a-scrutinee : (k n m : ℕ) → suc (k + n) ≡ k + suc n
in-a-scrutinee k n m = do rw (← +-suc) (elim (← m) [ zero ↦ refl | suc a ↦ refl ])
"
    );
    with(&src, |c| {
        admitted(c, "marked");
        for name in ["after-the-list", "in-an-entry", "in-a-scrutinee"] {
            let (s, _, m) = verdict(c, name);
            assert_eq!(s, Status::Rejected, "{name}: {m}");
            assert!(
                m.contains("a nested action `(← t)` runs just before the statement"),
                "{name}: {m}"
            );
        }
    });
}

/// What matching cannot reach comes from the list: a side condition, and a law record that fixes the operation
/// at the head of the lemma's side. The hypothesis `h` is an equation too, and need not be applied once used.
#[test]
fn a_given_fills_what_the_goal_does_not_show() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev side : (f : ℕ → ℕ) (k : ℕ) → k ≡ zero → f (k + k) ≡ f zero
side f k h = rw (cond, h) refl

record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  comm : (a b : A) → op a b ≡ op b a

abbrev op-comm : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a b : A) → op a b ≡ op b a
op-comm A op L a b = L.comm a b

abbrev law : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
law A op L f x y = rw (op-comm, L) refl

abbrev unlisted : (A : Type 0) (op : A → A → A) (L : IsComm A op) (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
unlisted A op L f x y = rw op-comm refl
"
    );
    with(&src, |c| {
        admitted(c, "side");
        admitted(c, "law");
        let (s, k, m) = verdict(c, "unlisted");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// A constant that a `mod _` block defines stands applied to the block's parameters: inside the block it takes
/// no further argument, so it is a given.
#[test]
fn a_constant_of_the_enclosing_block_is_a_given() {
    let src = format!(
        "{PRE}
record IsComm (A : Type 0) (op : A → A → A) : Type 0 where
  comm : (a b : A) → op a b ≡ op b a

abbrev op-comm : (A : Type 0) (op : A → A → A) (L : IsComm A op) (a b : A) → op a b ≡ op b a
op-comm A op L a b = L.comm a b

mod _ (A : Type 0) (op : A → A → A) (c : (a b : A) → op a b ≡ op b a) where
  abbrev laws : IsComm A op
  laws = record {{ comm = c }}

  abbrev uses : (f : A → A) (x y : A) → f (op x y) ≡ f (op y x)
  uses f x y = rw (op-comm, laws) refl
"
    );
    with(&src, |c| admitted(c, "uses"));
}

/// A path given fits a path argument only if its type and its two ends may fit: `e : a ≡ b`, listed before the
/// proof `h : k ≡ zero` that `cond` wants, is not taken for it.
#[test]
fn a_path_given_is_matched_by_its_ends() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev before : (f : ℕ → ℕ → ℕ) (k a b : ℕ) (e : a ≡ b) (h : k ≡ zero) → f (k + k) a ≡ f zero b
before f k a b e h = rw (cond, e, h) refl

abbrev after : (f : ℕ → ℕ → ℕ) (k a b : ℕ) (e : a ≡ b) (h : k ≡ zero) → f (k + k) a ≡ f zero b
after f k a b e h = rw (cond, h, e) refl
"
    );
    with(&src, |c| {
        admitted(c, "before");
        admitted(c, "after");
    });
}

/// `refl`, whose type is open, must not settle `n` as `zero` while the goal shows `k + k`.
/// Nor does a listed proof choose among instances: the first is taken, and the proof must fit it.
#[test]
fn a_side_condition_waits_for_the_search() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev early : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero
early f k = rw (cond, refl) refl

abbrev no-choice : (f : ℕ → ℕ → ℕ) (j k : ℕ) → k ≡ zero → f (j + j) (k + k) ≡ f (j + j) zero
no-choice f j k h = rw (cond, h) refl

abbrev written : (f : ℕ → ℕ → ℕ) (j k : ℕ) → k ≡ zero → f (j + j) (k + k) ≡ f (j + j) zero
written f j k h = rw (cond k, h) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "early");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("looks as if it fitted an argument of type `k ≡ 0`"),
            "{m}"
        );
        let (s, k, m) = verdict(c, "no-choice");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        admitted(c, "written");
    });
}

/// A given whose own type is still open fits, and taking it settles that type: `refl`, at `?a ≡ ?a`, for the proof
/// of `zero ≡ zero` that `cond` wants.
#[test]
fn a_given_whose_type_is_still_open_fits() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev open-given : (f : ℕ → ℕ) → f (zero + zero) ≡ f zero
open-given f = rw (cond, refl) refl
"
    );
    with(&src, |c| admitted(c, "open-given"));
}

/// An entry whose type a later argument decides may be an equation: a check that is refused without it waits for the type. What passes without it is made at once.
#[test]
fn a_refusal_waits_for_an_entry_of_an_unknown_type() {
    let src = format!(
        "{PRE}
axiom one : {{A C : Type 0}} → (A → C) → A → C
axiom never : {{A C : Type 0}} → (A → C) → C
axiom two : {{A B C : Type 0}} → (A → B → C) → A → B → C

mod _ (a w : ℕ) (P : ℕ → Type 0) (e : a ≡ w) (k : P a) (h : w ≡ zero) where
  by-rw : P zero → P a
  by-rw p = one (λ l. rw (e, l) p) h
  by-simp : P zero → P a
  by-simp p = one (λ l. simp (e, l) p) h
  at-a-term : P zero
  at-a-term = one (λ l. rw (e, l) at k) h
  in-a-list : P zero
  in-a-list = one (λ l. search only (rw (e, l) at k)) h
  a-given : P w → P a
  a-given p = one (λ l. rw (e, l) p) w
  types-it : (lem : P w → a ≡ zero) → P zero → P w × P a
  types-it lem p = never (λ l. (assumption, rw (lem, l) p))
  the-next-call : (g : ℕ → P zero) (t : P (suc a) → P zero) → P zero
  the-next-call g t = never (λ l. first_of (search only (t (search only (rw (e, l) at k))), search only (g l)))
  on-a-later-try : (t : a ≡ suc w → P a → P w) (g : ℕ → P zero) → P w → P a
  on-a-later-try t g p = two (λ j l. rw (e, l) (first_of (search only (t (cc only j) (search only k)), search only (p, g l)))) a w
  passed-over : (t : P (suc a) → ℕ → P zero) → P zero → P zero
  passed-over t p = one (λ l. first_of (search only p, search only (t (search only (rw (e, l) at k)) l))) a
  after-all-calls : P zero
  after-all-calls = one (λ l. first_of (search only (rw (e, l) at k), search only k)) h
  a-younger-blank : P w
  a-younger-blank = one (λ l. search only (rw (e, l) at k, let g = one {{C = ℕ}} (λ y. search only (y, a)) in g a)) a
"
    );
    with(&src, |c| {
        // (the match alone would tell the type of `l`, which is a blank from outside the call; or only a later call's text would)
        let refused = Vec::from_iter(c.decls.iter().filter(|d| !d.errors.is_empty()));
        assert_eq!(
            Vec::from_iter(refused.iter().map(|d| &*d.name)),
            ["types-it", "the-next-call"]
        );
        assert!(
            refused
                .iter()
                .all(|d| d.errors[0].words().contains("`never {A = …}`"))
        );
    });
}

/// A given whose type is a variable does not fit an argument of function type: `top : A`, listed before the law
/// record, is not taken for the relation that `le-top` leaves open.
#[test]
fn a_given_of_a_variable_type_fits_no_function_argument() {
    let src = format!(
        "{PRE}
record IsTop (A : Type 0) (le : A → A → Type 0) (top : A) : Type 0 where
  meet : A → A
  meet-top : meet top ≡ top

abbrev meet-top' : (A : Type 0) (le : A → A → Type 0) (top : A) (L : IsTop A le top) → L.meet top ≡ top
meet-top' A le top L = L.meet-top

abbrev uses : (A : Type 0) (le : A → A → Type 0) (top : A) (L : IsTop A le top) (f : A → A) → f (L.meet top) ≡ f top
uses A le top L f = rw (meet-top', top, L) refl
"
    );
    with(&src, |c| admitted(c, "uses"));
}

/// An open argument that is itself a type takes no given, and the refusal does not advise listing one.
#[test]
fn an_open_argument_that_is_a_type_is_to_be_written() {
    let src = format!(
        "{PRE}
abbrev typed : {{A : Type 0}} (a : A) (n : ℕ) → n + zero ≡ n
typed a n = +-zero n

abbrev listed : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
listed f k = rw (typed, ℕ, k) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "listed");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(m.ends_with("of type `Type 0`; write it"), "{m}");
    });
}

/// A call that reads a field of a record is opened where the record cannot be rebuilt around the rewritten field, so that the call and what it stands for get one verdict.
#[test]
fn a_call_is_opened_where_its_record_cannot_be_rebuilt() {
    let src = format!(
        "{PRE}
record T (P : ℕ → Type 0) : Type 0 where
  hi : ℕ × ℕ
  ok : P hi.0

abbrev top : {{P : ℕ → Type 0}} → T P → ℕ
top s = s.hi.0

abbrev next : {{P : ℕ → Type 0}} → T P → ℕ
next s = top s + zero

abbrev low : {{P : ℕ → Type 0}} → T P → ℕ
low s = s.hi.1

mod _ (P : ℕ → Type 0) (a b : T P) (g : T P → ℕ) (t : ℕ) (e : b.hi ≡ a.hi) (Q : ℕ → ℕ → Type 0) where
  a-call : top a ≡ t → top b ≡ t
  a-call h = rw e h

  two-calls : next a ≡ t → next b ≡ t
  two-calls h = rw e h

  beside-the-record : g b ≡ top a → g b ≡ top b
  beside-the-record h = rw e h

  before-the-record : Q (top a) (g b) → Q (top b) (g b)
  before-the-record h = rw e h

  after-the-record : Q (g b) (top a) → Q (g b) (top b)
  after-the-record h = rw e h

  both-calls : Q (top a) (low a) → Q (top b) (low b)
  both-calls h = rw e h

  both-calls-turned : Q (low a) (top a) → Q (low b) (top b)
  both-calls-turned h = rw e h

  the-record-alone : g a ≡ t → g b ≡ t
  the-record-alone h = rw e h
"
    );
    with(&src, |c| {
        for n in [
            "a-call",
            "two-calls",
            "beside-the-record",
            "before-the-record",
            "after-the-record",
            "both-calls",
            "both-calls-turned",
        ] {
            admitted(c, n);
        }
        let refused = verdict(c, "the-record-alone").1;
        assert_eq!(refused, Some(EK::RewriteMotiveIllTyped));
    });
}

/// A lemma over a bundle: its side is a field of the bundle it takes, `𝓜.op a b`, which fits the goal's `𝓜.op x y` and
/// takes `𝓜`. Nothing is listed.
#[test]
fn a_variable_under_a_projection_takes_the_goals_record() {
    let src = format!(
        "{PRE}
record Magma : Type 1 where
  Carrier : Type 0
  op : Carrier → Carrier → Carrier
  comm : (a b : Carrier) → op a b ≡ op b a

abbrev op-comm : (𝓜 : Magma) (a b : 𝓜.Carrier) → 𝓜.op a b ≡ 𝓜.op b a
op-comm 𝓜 a b = 𝓜.comm a b

abbrev bundle : (𝓜 : Magma) (f : 𝓜.Carrier → ℕ) (x y : 𝓜.Carrier) → f (𝓜.op x y) ≡ f (𝓜.op y x)
bundle 𝓜 f x y = rw op-comm refl
"
    );
    with(&src, |c| admitted(c, "bundle"));
}

/// `rw⁻¹` takes every equation of its list right to left, and `←` under it left to right.
#[test]
fn the_inverse_form_takes_a_list_too() {
    let src = format!(
        "{PRE}
abbrev both : (f : ℕ → ℕ) (k n : ℕ) → f (suc (k + n) + zero) ≡ f (k + suc n)
both f k n = rw⁻¹ (← +-zero, +-suc) refl
"
    );
    with(&src, |c| admitted(c, "both"));
}

/// A list must hold an equation.
#[test]
fn a_list_without_an_equation_is_refused() {
    let src = format!(
        "{PRE}
abbrev given-only : (k : ℕ) → k ≡ k
given-only k = rw (k, zero) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "given-only");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("needs an equation in its list"), "{m}");
    });
}

/// A function that ends in no path is no equation. Beside one it is a rule and a given for a side condition. Alone, it is taken for the
/// equation, gets its blanks, and is refused for what its type then is.
#[test]
fn a_sole_entry_that_is_no_equation_is_refused() {
    let src = format!(
        "{PRE}
abbrev idf : {{A : Type 0}} → A → A
idf x = x

abbrev listed : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
listed f k = rw (+-zero, f) refl

abbrev alone : (n : ℕ) → n ≡ n
alone n = rw idf refl

abbrev aloneAtℕ : (n : ℕ) → n ≡ n
aloneAtℕ n = rw suc refl
"
    );
    with(&src, |c| {
        admitted(c, "listed");
        let (s, k, m) = verdict(c, "alone");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        let (s, k, m) = verdict(c, "aloneAtℕ");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            "{m}"
        );
        assert!(m.contains("`ℕ → ℕ`, which ends in no path type"), "{m}");
    });
}

/// A declared constant that does not unfold here is a given, in the list of `rw` and of `simp`, by its name or through a set.
#[test]
fn a_constant_that_does_not_unfold_is_a_given() {
    let uses = |kw: &str| {
        format!(
            "
fact-{kw} : f (suc zero) ≡ suc zero
fact-{kw} = {kw} (l, fact) refl

set-{kw} : f (suc zero) ≡ suc zero
set-{kw} = {kw} both refl

laws-{kw} : (n : ℕ) → f (g n) ≡ f n
laws-{kw} n = {kw} (by-laws, laws) refl

level-{kw} : f zero ≡ zero
level-{kw} = {kw} (by-any, any) refl

idle-{kw} : (n : ℕ) → f (n + zero) ≡ f n
idle-{kw} n = {kw} (+-zero, fact, any, fact) refl

meant-to-open-{kw} : (n : ℕ) → f (n + zero) ≡ f (n + none)
meant-to-open-{kw} n = {kw} (+-zero, none) refl
"
        )
    };
    let src = format!(
        "{PRE}
data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

data Any {{ℓ}} : Type ℓ where
  one : Any

record Laws : Type 0 where
  k : ℕ

axiom f : ℕ → ℕ
axiom g : ℕ → ℕ
axiom l : (m : ℕ) → Pos m → f m ≡ m
axiom by-laws : (L : Laws) (n : ℕ) → g n ≡ n
axiom by-any : Any {{0}} → f zero ≡ zero

fact : Pos (suc zero)
fact = pos zero

laws : Laws
laws = record {{ k = zero }}

any {{ℓ}} : Any {{ℓ}}
any = one

none : ℕ
none = zero

axiom anything {{ℓ}} : Any {{ℓ}}

by-an-axiom : f zero ≡ zero
by-an-axiom = simp (by-any, anything) refl

ruleset both = (l, fact)
{}{}",
        uses("rw"),
        uses("simp")
    );
    with(&src, |c| {
        admitted(c, "by-an-axiom");
        for kw in ["rw", "simp"] {
            let of = |n: &str| {
                let n = format!("{n}-{kw}");
                (c.decls.iter().find(|d| d.name == n)).expect("declared")
            };
            for n in ["fact", "set", "laws", "level"] {
                admitted(c, &of(n).name);
                assert!(of(n).notes.is_empty(), "{n}-{kw}: {:?}", of(n).notes);
            }
            admitted(c, &of("idle").name);
            for idle in ["`fact` does not unfold", "`any` does not unfold"] {
                let told = of("idle").notes.iter().filter(|n| n.1.contains(idle));
                assert_eq!(told.count(), 1, "{kw}: {:?}", of("idle").notes);
            }
            let (s, _, m) = verdict(c, &of("meant-to-open").name);
            assert_eq!(s, Status::Rejected, "{kw}: {m}");
            assert!(m.contains("Besides, `none` does not unfold"), "{kw}: {m}");
        }
    });
}

/// A message quotes an entry whole. A bracket is no part of the term that it encloses, so an application's place in the text
/// ends before the bracket that shuts its last argument, and begins after one that opens its function.
#[test]
fn an_entry_is_quoted_with_the_brackets_at_its_ends() {
    let src = format!(
        "{PRE}
abbrev at-the-end : (g : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
at-the-end g f k = rw (+-zero, g (f (f k))) refl

abbrev at-both : (g : ℕ → ℕ → ℕ → ℕ) (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
at-both g f k = rw (+-zero, (g k) (f k)) refl
"
    );
    with(&src, |c| {
        for (name, entry) in [("at-the-end", "g (f (f k))"), ("at-both", "(g k) (f k)")] {
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let quoted = format!("made no use of `{entry}`");
            assert!(d.notes[0].1.contains(&quoted), "{name}: {:?}", d.notes);
        }
    });
}

/// No part of the goal fits; or the only part that fits names a variable bound inside the goal, which `rw`
/// passes by.
#[test]
fn a_goal_without_an_instance_is_refused() {
    let src = format!(
        "{PRE}
abbrev none : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k
none f k = rw +-suc refl

abbrev bound : (k : ℕ) → ((n : ℕ) → n + zero ≡ n)
bound k = rw +-zero (λ n. refl)
"
    );
    with(&src, |c| {
        for n in ["none", "bound"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
            assert!(m.contains("no part of the goal"), "{n}: {m}");
        }
    });
}

/// `double (suc k)` computes to `suc (k + suc k)`, which holds the written instance. (Bare, `+-suc` fits at the
/// call itself, whose unfolding is `suc k + suc k`.)
#[test]
fn a_call_that_computes_is_looked_into() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev inside : (f : ℕ → ℕ) (k : ℕ) → f (double (suc k)) ≡ f (suc (suc (k + k)))
inside f k = rw (+-suc k k) refl

abbrev at-the-call : (f : ℕ → ℕ) (k : ℕ) → f (double (suc k)) ≡ f (suc (suc (k + k)))
at-the-call f k = rw +-suc refl
"
    );
    with(&src, |c| {
        admitted(c, "inside");
        admitted(c, "at-the-call");
    });
}

/// A call whose eliminator waits on an argument APPLIED is stuck like one that waits on the argument itself: it
/// stays a call, and its other arguments are positions.
#[test]
fn a_call_stuck_on_an_argument_applied_stays_a_call() {
    let src = format!(
        "{PRE}
abbrev ap0 : (ℕ → ℕ) → ℕ → ℕ
ap0 x y = elim (x zero) [ zero ↦ y | suc _ ↦ y ]

abbrev bare : (f : ℕ → ℕ) (h : ℕ → ℕ) (k : ℕ) → f (ap0 h (k + zero)) ≡ f (ap0 h k)
bare f h k = rw +-zero refl

abbrev written : (f : ℕ → ℕ) (h : ℕ → ℕ) (k : ℕ) → f (ap0 h (k + zero)) ≡ f (ap0 h k)
written f h k = rw (+-zero k) refl
"
    );
    with(&src, |c| {
        admitted(c, "bare");
        admitted(c, "written");
    });
}

/// A call that has fired on one argument and now waits on another is shown as written, so that what its first
/// argument holds is a position. Naming it shows what it has computed to, whose scrutinee is one; so does the last walk.
#[test]
fn a_call_that_fired_and_waits_on_another_argument_is_shown_as_written() {
    let src = format!(
        "{PRE}
abbrev mx : ℕ → ℕ → ℕ
mx zero n = n
mx (suc m) zero = suc m
mx (suc m) (suc n) = suc (mx m n)

abbrev argument : (f : ℕ → ℕ) (k n : ℕ) → f (mx (suc (k + zero)) n) ≡ f (mx (suc k) n)
argument f k n = rw +-zero refl

data Bool : Type 0 where
  true false : Bool

abbrev ff : Bool → (ℕ → ℕ) → ℕ
ff true g = elim (g zero) [ zero ↦ zero | suc n ↦ n ]
ff false g = zero

abbrev shut : (f : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) → g zero ≡ m → f (elim m [ zero ↦ zero | suc n ↦ n ]) ≡ zero → f (ff true g) ≡ zero
shut f g m e h = rw e h

abbrev named : (f : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) → g zero ≡ m → f (elim m [ zero ↦ zero | suc n ↦ n ]) ≡ zero → f (ff true g) ≡ zero
named f g m e h = rw (e, ff) h
"
    );
    with(&src, |c| {
        for n in ["argument", "named", "shut"] {
            admitted(c, n);
        }
    });
}

/// A stuck call hides what its eliminator waits on, where it has computed that from its arguments: `gE a b` shows `a` and
/// `b`, not `a + b`. Naming `gE` opens the call, through a wrapper too, and then `a + b` is seen; so does the last walk.
#[test]
fn naming_a_stuck_definition_shows_what_its_eliminator_waits_on() {
    let src = format!(
        "{PRE}
abbrev gE : ℕ → ℕ → ℕ
gE n m = elim (n + m) [ zero ↦ zero | suc k ↦ k ]

abbrev wE : ℕ → ℕ → ℕ
wE n m = gE n m

abbrev hidden : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
hidden f a b c e t = rw e t

abbrev named : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (gE a b) ≡ zero
named f a b c e t = rw (e, gE) t

abbrev wrapped : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (elim c [ zero ↦ zero | suc k ↦ k ]) ≡ zero → f (wE a b) ≡ zero
wrapped f a b c e t = rw (e, gE) t
"
    );
    with(&src, |c| {
        for n in ["named", "wrapped", "hidden"] {
            admitted(c, n);
        }
    });
}

/// Which instance a bare lemma takes first. `suc (a + suc b) + c` computes, and `a + suc b` is left where the computation is stuck.
/// There it is no call. So `d + suc e` is the first instance of `+-suc`; in `late` the second `+-suc` has no other.
#[test]
fn a_bare_lemma_takes_a_call_before_what_a_stuck_eliminator_waits_on() {
    let src = format!(
        "{PRE}
abbrev first : (P : ℕ → ℕ → Type 0) (a b c d e : ℕ) (h : P (suc (a + suc b) + c) (suc (d + e))) → P (suc (a + suc b) + c) (d + suc e)
first P a b c d e h = rw +-suc h

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev pad : ℕ → List ℕ → List ℕ
pad zero x = x
pad (suc n) x = zero ∷ pad n x

abbrev late : (k : ℕ) (x : List ℕ) → pad (k + suc (suc zero)) x ≡ zero ∷ zero ∷ pad (k + zero) x
late k x = rw (+-suc, +-suc) refl
"
    );
    with(&src, |c| {
        admitted(c, "first");
        admitted(c, "late");
    });
}

/// A variable that the side mentions twice: `x + y` is no instance of `n + n`, and `z + z`, further on, is the first.
#[test]
fn a_variable_met_twice_must_stand_for_one_term() {
    let src = format!(
        "{PRE}
abbrev twice : (n : ℕ) → n + n ≡ n + n
twice n = refl

abbrev second : (f : ℕ → ℕ → ℕ) (x y z : ℕ) → f (x + y) (z + z) ≡ f (x + y) (z + z)
second f x y z = rw twice refl

abbrev none : (f : ℕ → ℕ) (x y : ℕ) → f (x + y) ≡ f (x + y)
none f x y = rw twice refl
"
    );
    with(&src, |c| {
        admitted(c, "second");
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "second")
            .expect("reported");
        assert!(
            d.notes
                .iter()
                .all(|(_, m)| !m.contains("took the first instance")),
            "{:?}",
            d.notes
        );
        let (s, k, m) = verdict(c, "none");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// Under the face `i = 0` of a dimension bound in the goal, `g i + zero` is `g 0 + zero`: what stands for the
/// variable is read there, and names nothing bound in the goal. So too for an instance that is not the first.
#[test]
fn an_instance_under_a_face_is_read_under_that_face() {
    let src = format!(
        "{PRE}
abbrev first : (f : ℕ → ℕ) (g : 𝕀 → ℕ) (v : (i : 𝕀) → ℕ [ i = 0 ↦ f (g 0) ]) → (i : 𝕀) → ℕ [ i = 0 ↦ f (g i + zero) ]
first f g v = rw +-zero v

abbrev hyp : (f : ℕ → ℕ) (g : 𝕀 → ℕ) (v : (i : 𝕀) → ℕ [ i = 0 ↦ f (g i + zero) ]) → (i : 𝕀) → ℕ [ i = 0 ↦ f (g 0) ]
hyp f g v = rw +-zero at v

abbrev later : (T : ℕ → Type 0) (g : 𝕀 → ℕ) (k : ℕ) (h : ℕ → T (k + zero)) → ℕ
later T g k h = let r : ((i : 𝕀) → T (k + zero) [ i = 0 ↦ h (g i + zero) ]) → ℕ = rw +-zero (λ _. zero) in zero
"
    );
    with(&src, |c| {
        admitted(c, "first");
        admitted(c, "hyp");
        let (s, k, m) = verdict(c, "later");
        assert_ne!(k, Some(EK::Internal), "{s:?} {m}");
    });
}

/// An instance under a binder that does not name the bound variable is an instance like any other.
#[test]
fn an_instance_under_a_binder_that_does_not_name_it_is_taken() {
    let src = format!(
        "{PRE}
abbrev under : (P : ℕ → ℕ → Type 0) (k : ℕ) → ((n : ℕ) → P n k) → (n : ℕ) → P n (k + zero)
under P k h = rw +-zero h
"
    );
    with(&src, |c| admitted(c, "under"));
}

/// A definition that only stands for something is opened, whether the list names it or not: `quadruple n` shows
/// `double n`. So are a constant and a `where`-bound function.
#[test]
fn what_only_stands_for_something_is_opened() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev quadruple : ℕ → ℕ
quadruple n = double (double n)

abbrev unnamed : (n m k : ℕ) → double n ≡ m → double m ≡ k → quadruple n ≡ k
unnamed n m k e h = rw e h

abbrev named : (n m k : ℕ) → double n ≡ m → double m ≡ k → quadruple n ≡ k
named n m k e h = rw (e, quadruple) h

abbrev one : ℕ
one = suc zero

abbrev constant : (f : ℕ → ℕ) (m : ℕ) → zero ≡ m → f (suc m) ≡ m → f one ≡ zero
constant f m e h = rw e h

abbrev local : (Q : ℕ → Type 0) (n m : ℕ) → suc n ≡ m → Q (suc m) → ℕ
local Q n m e h = let r : Q (up n) = rw e h in zero
  where
    up : ℕ → ℕ
    up n = suc (suc n)

abbrev local-named : (Q : ℕ → Type 0) (n m : ℕ) → suc n ≡ m → Q (suc m) → ℕ
local-named Q n m e h = let r : Q (up n) = rw (e, up) h in zero
  where
    up : ℕ → ℕ
    up n = suc (suc n)
"
    );
    with(&src, |c| {
        for n in ["unnamed", "named", "constant", "local", "local-named"] {
            admitted(c, n);
        }
    });
}

/// The next equation of a list meets what the one before has left, and there what was opened on the way to a rewritten place
/// stays open. That is the price of leaving it open, and it goes both ways.
/// - `found`: after `+-zero` has rewritten under the call `Le …`, `Le-is` finds its arguments under the binders of what `Le` stands for.
/// - `next-round` is admitted and `next-round-took-b` refused. `pr2` drops `b`. The first round of `simp` leaves `R (y , y)`, in which
///   nothing settles `L`'s `b`, so `L` is not applied.
#[test]
fn the_next_equation_meets_what_the_one_before_left_open() {
    let src = format!(
        "{PRE}
abbrev Le : ℕ → ℕ → Type 0
Le m n = (k : ℕ) → k + m ≡ n → ℕ

abbrev Le-is : (a b : ℕ) → Le a b ≡ ((j : ℕ) → j + a ≡ b → ℕ)
Le-is a b = refl

abbrev found : (f : ℕ → ℕ) (k : ℕ) → Le (f (k + zero)) (f zero)
found f k = rw (+-zero, Le-is) (λ j p. zero)

abbrev found-written-out : (f : ℕ → ℕ) (k : ℕ) → Le (f k) (f zero)
found-written-out f k = rw Le-is (λ j p. zero)

data Three : Type 0 where
  three : ℕ → (ℕ → ℕ) → ℕ → Three

abbrev G : ℕ → (ℕ → ℕ) → Three
G m h = three (h m) h m

abbrev G-suc : (a : ℕ) → G a (λ y. suc y) ≡ three (suc a) (λ y. suc y) a
G-suc a = refl

abbrev misled : (P : Three → Three → Type 0) (k c : ℕ) → P (three zero (λ y. zero) k) (three (suc c) (λ y. suc y) c)
    → P (G (k + zero) (λ y. zero)) (G c (λ y. suc y))
misled P k c h = rw (+-zero, G-suc) h

abbrev misled-written-out : (P : Three → Three → Type 0) (k c : ℕ) → P (three zero (λ y. zero) k) (three (suc c) (λ y. suc y) c)
    → P (G k (λ y. zero)) (G c (λ y. suc y))
misled-written-out P k c h = rw G-suc h

abbrev pr2 : ℕ → ℕ → ℕ × ℕ
pr2 a b = (a , a)

abbrev next-round : (R : ℕ × ℕ → Type 0) (c : ℕ → ℕ × ℕ) (y z : ℕ) → zero ≡ y → ((b : ℕ) → pr2 y b ≡ c b) → R (y , y) → R (pr2 zero z)
next-round R c y z e L h = simp (e, L) h

abbrev next-round-took-b : (R : ℕ × ℕ → Type 0) (c : ℕ → ℕ × ℕ) (y z : ℕ) → zero ≡ y → ((b : ℕ) → pr2 y b ≡ c b) → R (c z) → R (pr2 zero z)
next-round-took-b R c y z e L h = simp (e, L) h
"
    );
    with(&src, |c| {
        admitted(c, "found");
        admitted(c, "found-written-out");
        admitted(c, "next-round");
        let (s, k, m) = verdict(c, "next-round-took-b");
        assert_eq!((s, k), (Status::Rejected, Some(EK::TypeMismatch)), "{m}");
        // (In `misled-written-out`, `G k (λ y. zero)` looks like an instance of `G a (λ y. suc y)`, since two λs fit unread. It is
        // none, and is passed over. In `misled` the first step has left that call open, so there is nothing to be misled by.)
        admitted(c, "misled");
        admitted(c, "misled-written-out");
    });
}

/// Of two parts that fit with different arguments the first is rewritten and the second is left. A note says so at data that others
/// may read, and beside a refusal or a hole.
#[test]
fn the_first_of_several_instances_is_taken_and_the_others_are_told() {
    let src = format!(
        "{PRE}
abbrev first : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P a (b + zero) → P (a + zero) (b + zero)
first P a b h = rw +-zero h

shut : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P a (b + zero) → P (a + zero) (b + zero)
shut P a b h = rw +-zero h

abbrev proof : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a (b + zero)
proof f a b = rw +-zero

data Two : ℕ → ℕ → Type 0 where
  two : (a b : ℕ) → Two a b

abbrev indexed : (a b : ℕ) → Two a (b + zero) → Two (a + zero) (b + zero)
indexed a b h = rw +-zero h

holed : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
holed f a b = rw +-zero ?

rest : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P (a + zero) b → P (a + zero) (b + zero)
rest P a b h = rw +-zero h

closed : (f : ℕ → ℕ → ℕ) (a b : ℕ) → f (a + zero) (b + zero) ≡ f a b
closed f a b = rw +-zero

in-hand : (P : ℕ → ℕ → Type 0) (a b : ℕ) → P (a + zero) (b + zero) → P (a + zero) (suc b)
in-hand P a b h = rw +-zero at h

abbrev lhs : {{a b : ℕ}} → a ≡ b → ℕ
lhs {{a}} _ = a

abbrev by-its-type : (a b : ℕ) → a + zero ≡ b + zero → ℕ
by-its-type a b h = lhs (rw +-zero at h)
"
    );
    with(&src, |c| {
        for (name, status, told) in [
            ("first", Status::Admitted, true),
            ("shut", Status::Admitted, false),
            ("proof", Status::Admitted, false),
            ("indexed", Status::Admitted, true),
            ("holed", Status::HasHoles, true),
            ("rest", Status::Rejected, true),
            ("closed", Status::Rejected, true),
            ("in-hand", Status::Rejected, true),
            ("by-its-type", Status::Admitted, true),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            let note =
                |m: &String| m.contains("took the first instance") && m.contains("1 other part(s)");
            let said = (d.status, d.notes.iter().any(|it| note(&it.1)));
            assert_eq!(said, (status, told), "{name}: {:?}", d.notes);
        }
    });
}

/// The search for an instance ends at the one that is taken: what stands after it may be too large to walk. One that fits only at
/// a bundle that is looked up gives way to a later one that fits plainly.
#[test]
fn the_search_for_an_instance_ends_at_the_one_that_is_taken() {
    let src = format!(
        "{PRE}
data Tree : Type 0 where
  leaf : ℕ → Tree
  node : Tree → Tree → Tree

abbrev full : ℕ → ℕ → Tree
full zero k = leaf k
full (suc n) k = node (full n (k + k)) (full n (suc (k + k)))

abbrev five : ℕ
five = suc (suc (suc (suc (suc zero))))

before : (P : ℕ → Tree → Type 0) (a : ℕ) → P a (full (five + five + five + five + five) zero)
    → P (a + zero) (full (five + five + five + five + five) zero)
before P a h = rw +-zero h

record Op (A : Type 0) : Type 0 where
  op : A → A
  twice : (x : A) → (i : 𝕀) → A [ i = 0 ↦ op (op x) | i = 1 ↦ x ]

abbrev twice : {{A : Type 0}} ⦃o : Op A⦄ (x : A) → o.op (o.op x) ≡ x
twice ⦃o⦄ x = o.twice x

mod _ (flip : ℕ → ℕ) (law : (x : ℕ) → flip (flip x) ≡ x) (B : Type 0) (p : Op B) (P : ℕ → B → Type 0) (a : ℕ) (b : B) where
  instance abbrev flips : Op ℕ
  flips = record {{ op = flip; twice = law }}

  plain-later : P (flip (flip a)) b → P (flip (flip a)) (p.op (p.op b))
  plain-later h = rw twice h

  late-alone : P a b → P (flip (flip a)) b
  late-alone h = rw twice h
"
    );
    with(&src, |c| {
        for name in ["before", "plain-later", "late-alone"] {
            admitted(c, name);
        }
    });
}

/// `rw L at h` gives the hypothesis at its rewritten type, and states that type itself.
#[test]
fn rw_in_rewrites_the_type_of_a_term_in_hand() {
    let src = format!(
        "{PRE}
abbrev one : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
one P k h = rw +-zero at h

abbrev two : (P : ℕ → Type 0) (k n : ℕ) → P (k + suc (n + zero)) → P (suc (k + n))
two P k n h = rw (+-zero, +-suc) at h

abbrev back : (P : ℕ → Type 0) (k : ℕ) → P k → P (k + zero)
back P k h = rw (← (+-zero k)) at h

abbrev named : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
named P k h = let h' = rw +-zero at h in h'

abbrev absent : (P : ℕ → Type 0) (k n : ℕ) → P k → P k
absent P k n h = rw (+-zero n) at h
"
    );
    with(&src, |c| {
        for n in ["one", "two", "back", "named"] {
            admitted(c, n);
        }
        let (s, k, m) = verdict(c, "absent");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("endpoint in the hypothesis's type") && m.contains("`rw (e, d) at h`"),
            "{m}"
        );
        assert!(m.contains("`subst (λ x. …) e h`"), "{m}");
    });
}

/// A blank that stands under a binder inside an entry is admitted where it names none of the binders.
/// Under `let`s it always is: its spine names none of them, and the goal settles it as it settles any blank.
/// `inctx` and `settled₁` hold this. A blank that nothing settles is refused as such.
#[test]
fn a_blank_under_a_binder_inside_an_entry_is_moved_out_or_left_out() {
    let src = format!(
        "{PRE}
abbrev pk : ℕ → zero ≡ zero
pk m = refl

abbrev noctx : ℕ
noctx = rw (pk (let w : ℕ = _ in let e : ℕ = _ in e)) zero

abbrev inctx : (f : ℕ → ℕ) (k : ℕ) → f zero ≡ f zero
inctx f k = rw (pk (let w : ℕ = _ in let e : ℕ = _ in e)) refl

data Bx (A : Type 0) : Type 0 where
  mk : A → Bx A

abbrev bxr : (A : Type 0) → Bx A ≡ Bx A
bxr A = refl

abbrev settled₀ : Bx ℕ
settled₀ = rw (bxr (let y : ℕ = zero in _)) (mk zero)

abbrev settled₁ : ℕ → Bx ℕ
settled₁ k = rw (bxr (let y : ℕ = zero in _)) (mk zero)

abbrev underλ : (g : (ℕ → ℕ) → ℕ) (e : (h : ℕ → ℕ) → g h ≡ zero) (f : ℕ → ℕ) → f (g (λ x. x)) ≡ f zero
underλ g e f = rw (e (λ x. _)) refl
"
    );
    with(&src, |c| {
        admitted(c, "settled₀");
        admitted(c, "settled₁");
        for n in ["noctx", "inctx", "underλ"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert_ne!(d.status, Status::Admitted, "{n}");
            let said: Vec<String> = (d.errors.iter().map(|e| e.message.finding()))
                .chain(d.notes.iter().map(|(_, m)| m.clone()))
                .collect();
            assert!(
                !(said.iter()).any(|m| m.contains("kernel invariant") || m.contains("internal")),
                "{n}: {said:?}"
            );
        }
        for n in ["noctx", "inctx"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            assert!(m.contains("that this equation leaves open"), "{n}: {m}");
        }
    });
}

/// Two λs can look alike though they differ: `F (λ x. x) a` looks like an instance of `F (λ x. suc x) n`.
/// It is none, and is passed over, with nothing settled: the next part is taken.
/// So too for a written blank, at a level that the goal shows, and where every part that looks like an instance is none,
/// which is refused as a goal with no instance is.
#[test]
fn a_part_that_only_looks_like_an_instance_is_passed_over() {
    let src = format!(
        "{PRE}
abbrev later : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → ℕ → Type 0) (a b : ℕ)
  → P (F (λ x. x) a) b → P (F (λ x. x) a) (F (λ x. suc x) b)
later F lem P a b q = rw lem q

abbrev blank : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → ℕ → Type 0) (a b : ℕ)
  → P (F (λ x. x) a) b → P (F (λ x. x) a) (F (λ x. suc x) b)
blank F lem P a b q = rw (lem _) q

abbrev iter {{ℓ}} : {{A : Type ℓ}} → (A → A) → ℕ → A → A
iter f zero a = a
iter f (suc n) a = f (iter f n a)

abbrev const-iter {{ℓ}} : {{A : Type ℓ}} (n : ℕ) (a : A) → iter (λ x. a) n a ≡ a
const-iter zero a = refl
const-iter (suc n) a = refl

abbrev levels : (P : ℕ → ℕ → Type 0) (m a b : ℕ) → P (iter (λ x. x) m a) b → P (iter (λ x. x) m a) (iter (λ x. b) m b)
levels P m a b q = rw const-iter q

abbrev none : (F : (ℕ → ℕ) → ℕ → ℕ) (lem : (n : ℕ) → F (λ x. suc x) n ≡ n) (P : ℕ → Type 0) (a : ℕ)
  → P a → P (F (λ x. x) a)
none F lem P a q = rw lem q
"
    );
    with(&src, |c| {
        admitted(c, "later");
        admitted(c, "blank");
        admitted(c, "levels");
        let (s, k, m) = verdict(c, "none");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// An argument of a declared record type is filled from the list. A given that only looks fitting (its type's parameter is a
/// λ that differs from the wanted one) is passed over. Of two that fit, the first with which the goal holds something to
/// rewrite is taken: `second`'s goal is about `times`'s operation, and `plus` stands first in the list. With neither, the
/// form is refused. `a : A` is such an argument once `b₀ : Box Pt` has settled `A`, so it takes `p₀`, not the goal's `p₁`.
#[test]
fn of_the_givens_that_fit_a_record_argument_the_first_with_something_to_rewrite_is_taken() {
    let src = format!(
        "{PRE}
record Fixes (f : ℕ → ℕ) : Type 0 where
  at-zero : f zero ≡ zero

abbrev looks : (G : ℕ → ℕ) (e : Fixes (λ x. x) → (n : ℕ) → G n ≡ n) (r₁ : Fixes (λ x. x + x)) (r₂ : Fixes (λ x. x))
  (P : ℕ → Type 0) (a : ℕ) → P a → P (G a)
looks G e r₁ r₂ P a q = rw (e, r₁, r₂) q

record Mag : Type 0 where
  op : ℕ → ℕ → ℕ
  unit : (a : ℕ) → op a zero ≡ a

abbrev unit-of : (M : Mag) (a : ℕ) → M.op a zero ≡ a
unit-of M a = M.unit a

abbrev plus : Mag
plus = record {{ op = ◌+◌ ; unit = +-zero }}

infixl 7 ◌*'◌
abbrev ◌*'◌ : ℕ → ℕ → ℕ
zero *' n = zero
suc m *' n = suc (m *' n)

abbrev *'-zero : (n : ℕ) → n *' zero ≡ n
*'-zero zero = refl
*'-zero (suc n) = ap suc (*'-zero n)

abbrev times : Mag
times = record {{ op = ◌*'◌ ; unit = *'-zero }}

abbrev second : (P : ℕ → Type 0) (c : ℕ) → P c → P (c *' zero)
second P c q = rw (unit-of, plus, times) q

abbrev first : (P : ℕ → Type 0) (c : ℕ) → P c → P (c + zero)
first P c q = rw (unit-of, plus, times) q

abbrev neither : (P : ℕ → Type 0) (c : ℕ) → P c → P (suc c)
neither P c q = rw (unit-of, plus, times) q

record Pt : Type 0 where
  px : ℕ

record Box (A : Type 0) : Type 0 where
  val : A

abbrev settled : (H : (A : Type 0) → Box A → A → ℕ) (e : (A : Type 0) (b : Box A) (a : A) → H A b a ≡ zero)
  (b₀ : Box Pt) (p₀ p₁ : Pt) (P : ℕ → ℕ → Type 0) → P (H Pt b₀ p₁) zero → P (H Pt b₀ p₁) (H Pt b₀ p₀)
settled H e b₀ p₀ p₁ P q = rw (e, b₀, p₀) q
"
    );
    with(&src, |c| {
        admitted(c, "looks");
        admitted(c, "second");
        admitted(c, "first");
        admitted(c, "settled");
        let (s, k, m) = verdict(c, "neither");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(m.contains("no part of the goal"), "{m}");
    });
}

/// A side condition takes the first given that is of its type, not the first that looks so: `h₁`'s type differs from the
/// wanted one under a λ.
#[test]
fn a_side_condition_takes_the_first_given_of_its_type() {
    let src = format!(
        "{PRE}
abbrev side : (Q : (ℕ → ℕ) → Type 0) (e : (n : ℕ) → Q (λ x. n) → n + zero ≡ zero) (P : ℕ → Type 0) (k : ℕ)
  → Q (λ x. x) → Q (λ x. k) → P zero → P (k + zero)
side Q e P k h₁ h₂ q = rw (e, h₁, h₂) q
"
    );
    with(&src, |c| admitted(c, "side"));
}

/// What an earlier equation has put into the goal carries that equation's levels, and they count as settled:
/// `spin'`, which `swap` has put, and the goal's `Box {ℓ} α` show one level for `still`.
/// So too for a `simp` that meets what an `rw` has left.
#[test]
fn a_level_that_an_earlier_equation_has_settled_is_read_as_settled() {
    let src = format!(
        "{PRE}
data Box {{ℓ}} (A : Type ℓ) : Type ℓ where
  box : A → Box A

mod _ {{ℓ}} {{A : Type ℓ}} where
  abbrev spin : ℕ → Box A → Box A
  spin zero x = x
  spin (suc n) x = spin n x

  abbrev spin' : ℕ → Box A → Box A
  spin' zero x = x
  spin' (suc n) x = spin' n x

  abbrev swap : (n : ℕ) (x : Box A) → spin n x ≡ spin' n x
  swap zero x = refl
  swap (suc n) x = swap n x

  abbrev still : (n : ℕ) (x : Box A) → spin' n x ≡ x
  still zero x = refl
  still (suc n) x = still n x

mod _ {{ℓ}} {{α : Type ℓ}} where
  abbrev both : (n : ℕ) (x : Box α) → spin n x ≡ x
  both n x = rw (swap, still) refl

  abbrev both-simp : (n : ℕ) (x : Box α) → spin n x ≡ x
  both-simp n x = rw swap (simp still refl)

abbrev mono : (n : ℕ) (x : Box ℕ) → spin n x ≡ x
mono n x = rw (swap, still) refl
"
    );
    with(&src, |c| {
        admitted(c, "both");
        admitted(c, "both-simp");
        admitted(c, "mono");
    });
}

/// Where `simp` opens its list, the types of two givens show one level for a lemma if the two read alike:
/// the type of `mkR ◌+◌ zero`, which is elaborated in the list, and the type of `r`, at `0`.
#[test]
fn two_givens_show_one_level_if_the_two_read_alike() {
    let src = format!(
        "{PRE}
record R {{ℓ}} (A : Type ℓ) (op : A → A → A) : Type ℓ where
  tag : A

abbrev mkR {{ℓ}} : {{A : Type ℓ}} (op : A → A → A) → A → R A op
mkR op a = record {{ tag = a }}

infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + (m * n)

mod _ {{ℓ}} {{A : Type ℓ}} where
  abbrev pk : ℕ → A → A → A
  pk zero a b = a
  pk (suc k) a b = pk k a b

  abbrev pk' : ℕ → A → A → A
  pk' zero a b = a
  pk' (suc k) a b = pk' k a b

  abbrev pk-eq : (k : ℕ) (a b : A) → pk k a b ≡ pk' k a b
  pk-eq zero a b = refl
  pk-eq (suc k) a b = pk-eq k a b

  abbrev e : (op op' : A → A → A) (L : R A op) (M : R A op') (k : ℕ) (a b c : A) → op (op' (pk k a b) c) c ≡ op (op' (pk' k a b) c) c
  e op op' L M k a b c = ap (λ z. op (op' z c) c) (pk-eq k a b)

abbrev mixed : (r : R ℕ ◌*◌) (k a b c : ℕ) → pk k a b * c + c ≡ pk' k a b * c + c
mixed r k a b c = simp (e, mkR ◌+◌ zero, r) refl

abbrev both-synth : (k a b c : ℕ) → pk k a b * c + c ≡ pk' k a b * c + c
both-synth k a b c = simp (e, mkR ◌+◌ zero, mkR ◌*◌ zero) refl
"
    );
    with(&src, |c| {
        admitted(c, "mixed");
        admitted(c, "both-synth");
    });
}

/// Where more than one place of a round is at fault, the places that are not at fault are still rewritten.
/// The two `n + zero` need one another, and go in together; `h a` and `h b`, on which the types of `v₁` and `v₂` depend, are left
/// alone, and a note says so.
/// The two that need one another may stand at two depths (`h c` in a Π's domain and under it). One place of the same term may
/// be at fault (`w`'s type depends on it), at their depth or at another: the others go in without it, if the term stands at no
/// more than eight places. At nine, each is tried alone, and the two that need one another go in in the next round, in which
/// the term stands at three.
#[test]
fn places_at_fault_do_not_take_with_them_places_that_need_one_another() {
    let src = format!(
        "{PRE}
abbrev whole : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (U : ℕ → Type 0)
  → (T : (m : ℕ) → U m → (m' : ℕ) → U m' → Type 0) (h : ℕ → ℕ) (a b n : ℕ) (e : (x : ℕ) → h x ≡ x)
  → (v₁ : U (h a)) (v₂ : U (h b))
  → (Q n (g n) → T (h a) v₁ (h b) v₂) → Q (n + zero) (g (n + zero)) → T (h a) v₁ (h b) v₂
whole W g Q U T h a b n e v₁ v₂ t = simp (+-zero, e) t

abbrev two-depths : (U : ℕ → Type 0) (T : (m : ℕ) → U m → (m' : ℕ) → U m' → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x)
  → (R : (m : ℕ) → U m → Type 0) (a b c : ℕ) (v₁ : U (h a)) (v₂ : U (h b))
  → (((x : U c) → R c x) → T (h a) v₁ (h b) v₂) → ((x : U (h c)) → R (h c) x) → T (h a) v₁ (h b) v₂
two-depths U T h e R a b c v₁ v₂ t = simp e t

abbrev deeper-fault : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (Q : (m : ℕ) → W m → Type 0) (U : ℕ → Type 0)
  → (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → (Q c (g c) → T (h c) w → T (h b) v) → Q (h c) (g (h c)) → T (h c) w → T (h b) v
deeper-fault W g Q U T h e b c w v t = simp e t

abbrev one-of-them : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (Qb : (m : ℕ) → W m → (m' : ℕ) → U m' → Type 0) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → (Qb c (g c) (h c) w → T (h b) v) → Qb (h c) (g (h c)) (h c) w → T (h b) v
one-of-them W g U T h e Qb b c w v t = simp e t

abbrev one-of-them-deeper : (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ) (e : (x : ℕ) → h x ≡ x)
  → (R : (m : ℕ) → U m → Type 0) (S : Type 0 → Type 0 → Type 0 → Type 0) (b c : ℕ) (w : U (h c)) (v : U (h b))
  → S ((x : U c) → R c x) ((z₁ z₂ : ℕ) → T (h c) w) (T (h b) v)
  → S ((x : U (h c)) → R (h c) x) ((z₁ z₂ : ℕ) → T (h c) w) (T (h b) v)
one-of-them-deeper U T h e R S b c w v t = simp e t

abbrev eight : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (R : (m : ℕ) → W m → (m' : ℕ) → U m' → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0) (b c : ℕ)
  → (w : U (h c)) (v : U (h b)) → (R c (g c) (h c) w c c c c c → T (h b) v)
  → R (h c) (g (h c)) (h c) w (h c) (h c) (h c) (h c) (h c) → T (h b) v
eight W g U T h e R b c w v t = simp e t

abbrev nine : (W : ℕ → Type 0) (g : (m : ℕ) → W m) (U : ℕ → Type 0) (T : (m : ℕ) → U m → Type 0) (h : ℕ → ℕ)
  → (e : (x : ℕ) → h x ≡ x) (R : (m : ℕ) → W m → (m' : ℕ) → U m' → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0) (b c : ℕ)
  → (w : U (h c)) (v : U (h b)) → (R c (g c) (h c) w c c c c c c → T (h b) v)
  → R (h c) (g (h c)) (h c) w (h c) (h c) (h c) (h c) (h c) (h c) → T (h b) v
nine W g U T h e R b c w v t = simp e t
"
    );
    with(&src, |c| {
        let all = [
            "whole",
            "two-depths",
            "deeper-fault",
            "one-of-them",
            "one-of-them-deeper",
            "eight",
            "nine",
        ];
        for n in all {
            admitted(c, n);
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert!(
                d.notes.iter().any(|(_, m)| m.contains("left alone")),
                "{n}: {:?}",
                d.notes
            );
        }
    });
}

/// A call whose goal still holds a blank waits for the rest of the application that it stands in (spec §4.5), also where its list names a
/// lemma bare, with arguments not written. An entry of the list may be what decides the goal.
/// What only the call's own last argument would decide is still refused.
#[test]
fn a_call_with_a_bare_lemma_waits_for_its_goal() {
    let src = format!(
        "{PRE}
g : {{A : Type 0}} → ((x : A) → x ≡ x) → ℕ
g _ = zero

mod _ (P : ℕ → ℕ → Type 0) (f : ℕ → ℕ) (k : ℕ) where
  written : (tk : (b : ℕ) → P (k + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  written tk h = tk _ (rw (+-zero k) h) refl

  bare : (tk : (b : ℕ) → P (k + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  bare tk h = tk _ (rw +-zero h) refl

  two-bare : (tk : (b : ℕ) → P (k + zero + zero) b → b ≡ k + zero → ℕ) → P k k → ℕ
  two-bare tk h = tk _ (rw (+-zero, +-zero) h) refl

  an-entry-decides : ℕ
  an-entry-decides = g (λ x. rw⁻¹ (+-zero x) refl)

  an-entry-decides-before-a-bare-one : ℕ
  an-entry-decides-before-a-bare-one = g (λ x. rw (← (+-zero x), +-zero) refl)

  only-itself : (tk : (b : ℕ) → f (k + zero) ≡ b → ℕ) → ℕ
  only-itself tk = tk _ (rw +-zero refl)
"
    );
    with(&src, |c| {
        for n in [
            "written",
            "bare",
            "two-bare",
            "an-entry-decides",
            "an-entry-decides-before-a-bare-one",
        ] {
            admitted(c, n);
        }
        let (s, k, m) = verdict(c, "only-itself");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
    });
}

/// A call waits for its goal also where its list leaves something to be inferred (spec §4.5, condition (2)):
/// a lemma with a level parameter and an implicit argument, which the entry's own arguments decide (`applied`),
/// and an implicit argument that only the goal decides (`left-open`).
/// Each is admitted as the text with everything written is.
#[test]
fn a_call_whose_list_makes_a_metavariable_waits_for_its_goal() {
    let src = format!(
        "{PRE}
poly {{ℓ}} : {{A : Type ℓ}} (f : ℕ → A) (n : ℕ) → f (n + zero) ≡ f n
poly f n = ap f (+-zero n)

+-zero' : {{n : ℕ}} → n + zero ≡ n
+-zero' {{n = n}} = +-zero n

mod _ (f : ℕ → ℕ) (k : ℕ) (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) where
  written : f (k + zero) ≡ f k
  written = tr _ _ _ (rw (poly {{0}} {{A = ℕ}} f k) refl) refl

  applied : f (k + zero) ≡ f k
  applied = tr _ _ _ (rw (poly f) refl) refl

  left-open : f (k + zero) ≡ f k
  left-open = tr _ _ _ (rw +-zero' refl) refl

  by-simp : f (k + zero) ≡ f k
  by-simp = tr _ _ _ (simp (poly f) refl) refl

  two-wait : (both : (a b : ℕ) → f (k + zero) ≡ a → f (k + zero) ≡ b → a ≡ f k → b ≡ f k → ℕ) → ℕ
  two-wait both = both _ _ (rw (poly f) refl) (rw +-zero' refl) refl refl
"
    );
    with(&src, |c| {
        for n in ["written", "applied", "left-open", "by-simp", "two-wait"] {
            admitted(c, n);
        }
    });
}

/// What `rw` reports, as data: of each row's text the place of the refusal and its whole matter, as `antt report` writes it,
/// so that every field is held, printed or not. Every kind of refusal has a row.
#[test]
fn refusals_as_data() {
    use super::matter_decl::{bare, first_error, hold, hold_words};
    use serde_json::{Value, json};
    let by = |tactic: &str, code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": bare(tactic), "found": found });
    let goal = || json!({ "form": "the-goal" });
    let open = |nth: u32, among: u32, named: Option<&str>| json!({ "nth": nth, "among": among, "named": named.map(bare) });
    // (two types that look alike, so that what stands for `f` is of another type than `f`; and a λ, which has no type of its own to settle the level by)
    const SHAPES: &str = "\
data U : Type 0 where
  u0 : U
  u1 : U

data B : Type 0 where
  tt : B
  ff : B

abbrev flip : U → U
flip u0 = u1
flip u1 = u0

axiom hh {ℓ} : {D : Type ℓ} (d : D) → U

axiom lq : (f : B → B) → hh {D = B → B} f ≡ u0

axiom lv {ℓ} : (f : Type (ℓ + 1) → B) → hh {D = Type (ℓ + 1) → B} f ≡ u0
";
    let looks_like = |whole: &str, side: &str, stands_there: &str| {
        let named = if stands_there == "y" { "n" } else { "f" };
        json!({ "looks_like": {
            "tactic": bare("rw"), "rewrites": goal(), "whole": whole, "side": side, "stands_there": stands_there, "argument": open(1, 1, Some(named)),
        } })
    };
    let rows: Vec<(String, &str, Value)> = vec![
        (
            "t : (k : ℕ) → k ≡ k\nt k = rw (k, zero) refl".into(),
            "(k, zero)",
            by("rw", "rw-list-has-no-equation", "call-ill-formed", json!({ "tactic": bare("rw") })),
        ),
        // (`rw⁻¹` is told by its own name)
        (
            "t : (k : ℕ) → k ≡ k\nt k = rw⁻¹ (k, zero) refl".into(),
            "(k, zero)",
            by("rw⁻¹", "rw-list-has-no-equation", "call-ill-formed", json!({ "tactic": bare("rw⁻¹") })),
        ),
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f (k + zero)\nt f k = rw (← +-zero) refl".into(),
            "+-zero",
            by("rw", "rw-side-to-find-is-a-bare-variable", "entry-unusable", json!({ "tactic": bare("rw"), "rewrites": goal() })),
        ),
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k\nt f k = rw +-suc refl".into(),
            "+-suc",
            by(
                "rw",
                "rw-no-part-is-an-instance",
                "nothing-found",
                json!({ "tactic": bare("rw"), "rewrites": goal(), "whole": "f k ≡ f k", "side": "?0 f k + suc (?1 f k)", "the_other_side_fits": null }),
            ),
        ),
        // (the type of a term in hand)
        (
            "t : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k → f k ≡ f k\nt f k h = rw +-suc at h".into(),
            "+-suc",
            by(
                "rw",
                "rw-no-part-is-an-instance",
                "nothing-found",
                json!({ "tactic": bare("rw"), "rewrites": { "form": "the-type-of-a-hypothesis" }, "whole": "f k ≡ f k", "side": "?4 f k h + suc (?5 f k h)", "the_other_side_fits": null }),
            ),
        ),
        (
            "cond : (n : ℕ) → n ≡ zero → n + n ≡ zero\ncond n h = rw h refl\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero\nt f k = rw (cond, refl) refl".into(),
            "cond",
            by("rw", "rw-given-does-not-fit", "entry-unusable", json!({ "given": "refl {A = ℕ} {a = k}", "wanted": "k ≡ 0" })),
        ),
        (
            format!("{SHAPES}\nt : hh {{D = U → U}} flip ≡ u0\nt = rw lq refl"),
            "lq",
            by(
                "rw",
                "rw-part-is-not-of-the-arguments-type",
                "nothing-found",
                looks_like("hh flip ≡ u0", "hh {D = B → B} ?0", "flip"),
            ),
        ),
        (
            format!("{SHAPES}\nt : hh {{D = Type 1 → B}} (λ _. tt) ≡ u0\nt = rw lv refl"),
            "lv",
            by(
                "rw",
                "rw-part-cannot-be-checked-yet",
                "not-determined-yet",
                looks_like(
                    "hh {D = Type 1 → B} (λ x. tt) ≡ u0",
                    "hh {?ℓ2 + 2} {D = Type (?ℓ2 + 1) → B} ?1",
                    "λ x. tt",
                ),
            ),
        ),
    ];
    let mut rows = rows;
    // (Under the face `j = 0`, `y` is a number, so what is noted there is held to the argument's type. In the call's own context it is of the type `L j`, so it is not taken.)
    rows.push((
        format!(
            "{SHAPES}\nt : (L : (i : 𝕀) → Type 0 [ i = 0 ↦ ℕ | i = 1 ↦ U ]) (c₀ : (n : ℕ) (k : 𝕀) → ℕ [ k = 0 ↦ zero ]) (Q : ℕ → Type 0) (j : 𝕀) (y : L j) (w : Q zero) → Q (hcom 0 1 zero [ j = 0 ↦ k. c₀ (y + zero) k ])\nt L c₀ Q j y w = rw +-zero _"
        ),
        "+-zero",
        by(
            "rw",
            "rw-part-is-not-of-the-arguments-type",
            "nothing-found",
            looks_like(
