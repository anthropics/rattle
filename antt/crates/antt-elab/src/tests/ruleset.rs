// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ruleset S = (…)`: a name for a list of lemmas, end to end in one file.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

const PRE: &str = "\
pub data ℕ : Type 0 where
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

/// A set stands for its members, in its place in the list; a set may list a set; one entry needs no parentheses.
#[test]
fn a_set_stands_for_its_members() {
    let src = format!(
        "{PRE}
ruleset Nat·simp = (+-zero, +-suc)

ruleset One = +-zero

ruleset Both = (One, +-suc)

abbrev a : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
a f k = simp Nat·simp refl

abbrev b : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
b f k = simp Both refl

abbrev c : (f g : ℕ → ℕ) (e : (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k + zero) ≡ f k
c f g e k = simp (One, e) refl
"
    );
    with(&src, |c| {
        for n in ["Nat·simp", "One", "Both", "a", "b", "c"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// `←` marks a member where the set is declared: the equation is taken right to left.
#[test]
fn a_member_may_be_marked_back() {
    let src = format!(
        "{PRE}
abbrev suc-+ : (n k : ℕ) → suc (n + k) ≡ n + suc k
suc-+ zero k = refl
suc-+ (suc n) k = ap suc (suc-+ n k)

ruleset Turned = (← suc-+, +-zero)

ruleset Forth = (suc-+, +-zero)

abbrev turned : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
turned f k = simp Turned refl

abbrev forth : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
forth f k = simp Forth refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "turned");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        // (left to right the same lemma leads away from the goal's other side)
        let (s, _, m) = verdict(c, "forth");
        assert_ne!(s, Status::Admitted, "{m}");
    });
}

/// What a set may not list, and where its name may not stand.
#[test]
fn what_is_refused() {
    let src = format!(
        "{PRE}
ruleset Applied = (+-zero zero, +-suc)

ruleset Sort = (ℕ, +-suc)

data Even : Type 0 where
  base : Even

data Odd : Type 0 where
  base : Odd

ruleset Shared = (base, +-suc)

ruleset Each = (Even.base, Odd.base)

data Bad : Type 0 where
  bad : zero → Bad

ruleset OnBadCon = (bad)

ruleset Good = (+-zero, +-suc)

ruleset BackSet = (← Good)

abbrev term : ℕ
term = Good

abbrev backuse : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
backuse f k = simp (← Good) refl

ruleset OnBad = (Applied, +-suc)
"
    );
    with(&src, |c| {
        let (s, _, m) = verdict(c, "Applied");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        let (s, _, m) = verdict(c, "Sort");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("and `ℕ` is none of these"), "{m}");
        // (written out one by one, the two would not be the shared name: `rw` refuses a shared name but takes each constructor alone)
        let (s, _, m) = verdict(c, "Shared");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(
            m.contains("2 constructors in scope here share this name"),
            "{m}"
        );
        let (s, _, m) = verdict(c, "Each");
        assert_eq!(s, Status::Admitted, "{m}");
        // (what was not admitted is the data type: a constructor is no declaration)
        let d = (c.decls.iter().find(|d| d.name == "OnBadCon")).expect("a report");
        assert_ne!(d.status, Status::Admitted);
        assert_eq!(d.depends_on_unadmitted, ["Bad"]);
        let (s, _, m) = verdict(c, "BackSet");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("`←` marks one equation"), "{m}");
        let (s, _, m) = verdict(c, "term");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("is a `ruleset`"), "{m}");
        let (s, _, m) = verdict(c, "backuse");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("`←` marks one equation"), "{m}");
        let (s, _, m) = verdict(c, "OnBad");
        assert_ne!(s, Status::Admitted, "{m}");
    });
}

/// The note on what was never applied goes by the entries as they are written: a set is named if none of its members
/// was applied, and no member is named by itself. A name met twice in one direction counts to each set that has it.
#[test]
fn the_note_names_a_set_and_not_its_members() {
    let src = format!(
        "{PRE}
ruleset A = (+-zero, +-suc)

ruleset Idle = +-suc

abbrev some : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
some f k = simp A refl

abbrev none : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
none f k = simp (+-zero, Idle) refl

abbrev twice : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
twice f k = simp (A, Idle) refl

abbrev shared : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
shared f k = simp (+-zero, A) refl

data Le : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → Le zero n
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)

ruleset Intro = (z≤, s≤)

ruleset Mixed = (+-zero, z≤)

one-of-two : (n : ℕ) → Le zero n
one-of-two n = search Intro

one-of-two-written : (n : ℕ) → Le zero n
one-of-two-written n = search (z≤, s≤)

abbrev beside : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
beside f k = simp Mixed refl

abbrev beside-written : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
beside-written f k = simp (+-zero, z≤) refl

same : ℕ → ℕ
same n = n

ruleset Opens = (same, +-suc)

opening : (f : ℕ → ℕ) (k : ℕ) → f (same (k + zero)) ≡ f k
unfolding same
opening f k = simp (+-zero, Opens)

if-le : (n : ℕ) → Le zero n → same n ≡ n
unfolding same
if-le n h = refl

zero-le : (n : ℕ) → Le zero n
zero-le n = z≤ n

ruleset Proves = (zero-le, +-suc)

proving : (k : ℕ) → same k ≡ k
proving k = simp (if-le, Proves)

if-one : Le zero (suc zero) → (n : ℕ) → same n ≡ n
unfolding same
if-one h n = refl

zero-le-one : Le zero (suc zero)
zero-le-one = z≤ (suc zero)

ruleset Fills = (zero-le-one, +-suc)

filling : (k : ℕ) → same k ≡ k
filling k = simp (if-one, Fills)
"
    );
    with(&src, |c| {
        let notes = |n: &str| {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
            d.notes.iter().map(|(_, m)| m.clone()).collect::<Vec<_>>()
        };
        assert!(notes("some").is_empty(), "{:?}", notes("some"));
        assert!(
            notes("none")
                .iter()
                .any(|m| m.ends_with("never applied `Idle`")),
            "{:?}",
            notes("none")
        );
        // (`+-suc` came in with `A`, so `Idle` brings nothing)
        assert!(notes("twice").is_empty(), "{:?}", notes("twice"));
        // (`+-zero` was applied, and `A` has it too)
        assert!(notes("shared").is_empty(), "{:?}", notes("shared"));
        // (a set has done something if it holds a definition to open, or a lemma that has proved a side condition or filled an argument)
        for busy in ["opening", "proving", "filling"] {
            assert!(notes(busy).is_empty(), "{:?}", notes(busy));
        }
        // (a constructor that did nothing is named where it is written, and not where a set brought it)
        for (by_the_set, written, idle) in [
            (
                "one-of-two",
                "one-of-two-written",
                "`search` made no use of `s≤`",
            ),
            ("beside", "beside-written", "`simp` made no use of `z≤`"),
        ] {
            assert!(notes(by_the_set).is_empty(), "{:?}", notes(by_the_set));
            assert!(
                notes(written).iter().any(|m| m.starts_with(idle)),
                "{:?}",
                notes(written)
            );
        }
    });
}

/// A name that a set has brought in may stand in the list again, and is then a given as any written name is.
#[test]
fn a_name_written_after_a_set_that_holds_it_is_still_a_given() {
    let src = format!(
        "{PRE}
ruleset Z = +-zero

abbrev first : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
first f g post k = simp (+-zero, Z, post) refl

abbrev after : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
after f g post k = simp (Z, +-zero, post) refl

-- the set supplies no argument, but its equation proves the condition once that is entered
abbrev alone : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
alone f g post k = simp (Z, post) refl

abbrev unproved : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ suc n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
unproved f g post k = simp (Z, post) refl
"
    );
    with(&src, |c| {
        for n in ["first", "after", "alone"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (what filled the argument is the name as written: the set did nothing)
        let d = (c.decls.iter().find(|d| d.name == "after")).expect("declared");
        assert!(
            (d.notes.iter()).any(|(_, m)| m.ends_with("never applied `Z`")),
            "{:?}",
            d.notes
        );
        let (s, _, m) = verdict(c, "unproved");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("nothing supplies that argument"), "{m}");
    });
}

/// The word is reserved: a text that declares it as a name is told so, and a reserved word as a set's name likewise.
#[test]
fn the_word_is_reserved() {
    for (src, says) in [
        (
            "ruleset : Type 1\nruleset = Type 0\n",
            "cannot be declared as a name",
        ),
        ("ruleset in = (x)\n", "«in»"),
    ] {
        with(src, move |c| {
            let all = format!("{:?} {:?}", c.stopped, c.decls);
            assert!(all.contains(says), "{says}: {all}");
        });
    }
}

/// The same of a constant: a law record that a set lists (where it is only a definition to open) and the list names again.
#[test]
fn a_law_record_written_after_a_set_that_lists_it_is_still_a_given() {
    let src = format!(
        "{PRE}
record IsUR (A : Type 0) (op : A → A → A) : Type 0 where
  unit : A
  unit-r : (a : A) → op a unit ≡ a

abbrev op-unit-r : (A : Type 0) (op : A → A → A) (L : IsUR A op) (a : A) → op a L.unit ≡ a
op-unit-r A op L a = L.unit-r a

abbrev plusL : IsUR ℕ ◌+◌
plusL = record {{ unit = zero ; unit-r = +-zero }}

ruleset S = (op-unit-r, plusL)

abbrev before : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
before f k = simp (plusL, S) refl

abbrev after : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
after f k = simp (S, plusL) refl
"
    );
    with(&src, |c| {
        for n in ["S", "before", "after"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
    });
}

/// A set may stand in a `mod _` block and list the block's own definitions. Used inside the block, such a member
/// shares the block's parameters with the declaration at hand, as its bare name written there would. After the block the
/// set's name is still in scope, and a member's block parameters are arguments like any others: found by the match, or
/// filled from the list. Nothing is asked of a lemma where a set that lists it is declared.
#[test]
fn a_set_may_stand_in_a_module_block() {
    let src = format!(
        "{PRE}
pub record IsComm (G : Type 0) (mul : G → G → G) : Type 0 where
  pub comm : (a b : G) → mul a b ≡ mul b a
  pub assoc : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)

mod _ (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) where
  open 𝓒 use comm as commˢ, assoc as assocˢ

  abbrev pub assoc·s : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  assoc·s = assocˢ

  abbrev pub comm·s : (a b : G) → mul a b ≡ mul b a
  comm·s = commˢ

  abbrev pub left-comm·s : (a b c : G) → mul a (mul b c) ≡ mul b (mul a c)
  left-comm·s a b c = rw (← assocˢ, commˢ a b, assocˢ) refl

  pub ruleset laws = (assoc·s, comm·s, left-comm·s)

  abbrev pub inside : (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
  inside a b c = simp laws refl

  pub ruleset Opened = (assocˢ, commˢ)

  ruleset hidden = (assoc·s, +-zero)

  abbrev pub by-hidden : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  by-hidden a b c = simp hidden refl

  mod _ (u : G) (unit : (a : G) → mul u a ≡ a) where
    abbrev pub unit·s : (a : G) → mul u a ≡ a
    unit·s = unit

    pub ruleset deeper = (laws, unit·s)

    abbrev pub nested : (a b : G) → mul (mul u b) a ≡ mul a b
    nested a b = simp deeper refl

abbrev pub outside : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
outside G mul 𝓒 a b c = simp (laws, 𝓒) refl

abbrev pub outside-bare : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
outside-bare G mul 𝓒 a b c = simp laws refl

mod _ (k : ℕ) where
  abbrev pub bare-side : (n : ℕ) → n ≡ n + zero
  bare-side zero = refl
  bare-side (suc n) = ap suc (bare-side n)

  ruleset Bad = (bare-side, +-suc)
"
    );
    with(&src, |c| {
        for n in [
            "laws",
            "inside",
            "hidden",
            "by-hidden",
            "deeper",
            "nested",
            "outside",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
        }
        // (a name that `open` brings in is the block's own, and no declared definition)
        let (s, _, m) = verdict(c, "Opened");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        // (after the block nothing supplies the law record, which the goal does not show)
        let (s, k, m) = verdict(c, "outside-bare");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        // (`simp` could not take `bare-side`: a call will be told so, as of a list)
        let (s, k, m) = verdict(c, "Bad");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
    });
}

/// A `where` block holds no set, whether its declaration stands at the top level or inside `mod _`: the parser refuses
/// the word there.
#[test]
fn a_set_does_not_stand_in_a_where_block() {
    for src in [
        "f : Type 1\nf = Type 0\n  where\n    ruleset W = f\n",
