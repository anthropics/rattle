// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pattern abbrev`: a marked definition heads a pattern, which is read as what its call computes to.

use super::axioms::{Room, over, run_over};
use crate::session::{LibraryChecked, Status};

const LOW: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ

pub data T (A : Type 0) : ℕ → Type 0 where
  nil : T A zero
  cons : {n : ℕ} → A × Unit {0} → T A n → T A (suc n)

pattern abbrev pub None : {A : Type 0} → T A zero
None = nil

pattern abbrev pub Two : ℕ → ℕ → T ℕ (suc (suc zero))
Two a b = cons (a, tt) (cons (b, tt) None)

pub data Bit : Type 0 where\n  o i : Bit

pattern abbrev pub Off : Bit
Off = o
";

fn check(top: &str) -> LibraryChecked {
    let top = format!("from Low use ℕ, zero, suc, T, None, Two, Bit, Off, i\n\n{top}");
    run_over(&[("Low", LOW), ("Top", &top)], &["Top"], |mut opts| {
        opts.allow_holes = true;
        opts
    })
}

fn said(c: &LibraryChecked, name: &str) -> (Status, String) {
    let top = c.module("Top").expect("reported");
    let d = (top.decls.iter().find(|d| d.name == name)).expect("a row");
    let goals = (d.goals.iter().flat_map(|g| &g.goal)).map(|g| g.glued.clone());
    let errors = d.errors.iter().map(|e| e.words().into_owned());
    (d.status, errors.chain(goals).collect())
}

#[test]
fn it_matches_in_clauses_blocks_and_cases_and_its_clause_computes() {
    let c = check(
        "abbrev second : T ℕ (suc (suc zero)) → ℕ\nsecond (Two _ (suc b)) = b\nsecond (Two a zero) = a

computes : (a b : ℕ) → Id ℕ (second (Two a (suc b))) b\ncomputes a b = refl

bare : Bit → ℕ\nbare Off = zero\nbare i = suc zero

in-a-case : Bit → ℕ\nin-a-case x = elim x [ Off ↦ zero | i ↦ go None ]\n  where\n    go : T Bit zero → ℕ\n    go None = zero

mutual\n  one : Bit → ℕ\n  one Off = zero\n  one i = zero\n\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero

abbrev Of : Bit → Type 0\nOf Off = ℕ\nOf i = Bit

abbrev next : (b : Bit) → Of b → ℕ\nnext Off n = n\nnext i _ = zero

data M : Bit → Type 0 where\n  sup : {b : Bit} → (a : Of b) → T ℕ (next b a) → M b

pattern abbrev Tip : M Off\nTip = sup zero None

sorted : M Off → ℕ\nsorted Tip = zero\nsorted (sup (suc n) _) = n

by-a-motive : (n : ℕ) → T ℕ n → ℕ\nby-a-motive n x = elim x as (λ m _. ℕ) [ None ↦ zero | Low.cons y z ↦ zero ]

pattern : ℕ → ℕ\npattern n = n

data Beside : Type 0 where\n  c : ℕ → Beside\n  p : (x : Beside) (t : T ℕ zero) (r : 𝕀) → Beside [ r = 0 ↦ c (elim t [ None ↦ zero ]) | r = 1 ↦ x ]
",
    );
    for name in [
        "second",
        "computes",
        "bare",
        "in-a-case",
        "one",
        "sorted",
        "by-a-motive",
        "pattern",
        "Beside",
    ] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
}

#[test]
fn an_argument_stands_again_where_matching_forces_it() {
    let c = check(
        "data P : Type 0 where\n  mk : (a b : ℕ) → Id ℕ a b → P

pattern abbrev both : ℕ → P\nboth x = mk x x refl

pattern abbrev tuple : ℕ → (a : ℕ) × (b : ℕ) × Id ℕ a b\ntuple x = (x, x, refl)

abbrev f : P → (a : ℕ) × (b : ℕ) × Id ℕ a b → ℕ\nf (both zero) (tuple y) = y\nf (both (suc x)) (tuple y) = x

computes : (x y : ℕ) → Id ℕ (f (both (suc x)) (tuple y)) x\ncomputes x y = refl
",
    );
    for name in ["both", "tuple", "f", "computes"] {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
}

const AT_ONE_INDEX: &str = "from Low use o

data U : Bit → Type 0 where\n  mk : {b : Bit} → ℕ → U b

pattern abbrev on : ℕ → U i\non n = mk n

data W : Type 0 where\n  w : (b : Bit) → U b → W
";

/// A clause with a name where one above it has a constructor stands for its copies, and `on` is held to its call in each, whatever the body is.
/// (`= o` is a wrong body: the words show which refusal is told first.)
#[test]
fn it_is_held_to_its_call_in_each_case_that_its_clause_covers() {
    let c = check(&format!(
        "{AT_ONE_INDEX}
by_clauses : (b : Bit) → U b → ℕ\nby_clauses o (mk n) = n\nby_clauses b (on n) = n

by_cases : W → ℕ\nby_cases x = elim x [ w o (mk n) ↦ n | w b (on n) ↦ n ]

with_a_motive : W → ℕ\nwith_a_motive x = elim x as (λ _. ℕ) [ w o (mk n) ↦ n | w b (on n) ↦ n ]

unnamed : ⦃b : Bit⦄ → U b → ℕ\nunnamed ⦃b = o⦄ (mk n) = n\nunnamed (on n) = n

data V : Type 0 where\n  v : ⦃b : Bit⦄ → U b → V

left_out : V → ℕ\nleft_out (v ⦃b = o⦄ (mk n)) = n\nleft_out (v (on n)) = n

absurd : (b : Bit) → U b → T ℕ zero → Id Bit b o → ℕ\nabsurd o u x q = zero\nabsurd b u None q = elim q [ ]

data Empty : Type 0 where

empty : (b : Bit) → U b → Empty → ℕ\nempty o (mk n) e = n\nempty b (on n) e = elim e [ ]

data WE : Type 0 where\n  we : (b : Bit) → U b → Empty → WE

empty_case : WE → ℕ\nempty_case x = elim x [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]

empty_method : WE → ℕ\nempty_method x = elim x as (λ _. ℕ) [ we o (mk n) e ↦ n | we b (on n) e ↦ elim e [ ] ]

empty_alone : (b : Bit) → U b → Empty → ℕ\nempty_alone b (on n) e = elim e [ ]

empty_at_o : U o → Empty → ℕ\nempty_at_o (on n) e = elim e [ ]

empty_in_part : (b : Bit) → U b → Empty → ℕ\nempty_in_part i (mk n) e = n\nempty_in_part b (on n) e = elim e [ ]

empty_case_alone : WE → ℕ\nempty_case_alone x = elim x [ we b (on n) e ↦ elim e [ ] ]

empty_method_alone : WE → ℕ\nempty_method_alone x = elim x as (λ _. ℕ) [ we b (on n) e ↦ elim e [ ] ]

data X : Type 0 where\n  x0 : X\n  x1 : ⦃b : Bit⦄ → ℕ → X

pattern abbrev at_o : ℕ → X\nat_o n = x1 ⦃b = o⦄ n

takes_more : X → (ℕ → Empty) → ℕ\ntakes_more (at_o n) h = elim (h n) [ ]\ntakes_more _ h = zero

data WF (F : Bit → Bit) : Type 0 where\n  wf : (b : Bit) → U (F b) → WF F

app : {{F : Bit → Bit}} → (WF F → ℕ) → ℕ\napp k = zero

chosen : ℕ\nchosen = app (elim [ wf o (mk n) ↦ n | wf b (on n) ↦ n ])

data By (A : Type 0) : Type 0 where\n  by : A → By A\n  y0 : By A

pattern abbrev pb : {{A : Type 0}} → A → By A\npb a = by a

pattern abbrev pn : ℕ → By ℕ\npn a = by a

app_by : {{A : Type 0}} → (By A → ℕ) → ℕ\napp_by k = zero

forced : ℕ\nforced = app_by (elim [ y0 ↦ zero | pn a ↦ a ])

told_later : By ℕ → ℕ\ntold_later x = let k : By _ → ℕ = elim [ y0 ↦ zero | pb a ↦ zero ] in k x

data P : Bit → Type 0 where\n  p : P i

opened : (r : Bit × Bit) → P r.0 → U r.0 → ℕ\nopened r p (on n) = n

opened_apart : (r : Bit × Bit) → P r.0 → U r.1 → ℕ\nopened_apart r p (on n) = n

abbrev El : Bit → Type 0\nEl o = Bit\nEl i = ℕ

data S : Bit → Type 0 where\n  s : {{b : Bit}} → El b → S b

pattern abbrev s_i : ℕ → S i\ns_i n = s n

another_domain : (b : Bit) → S b → ℕ\nanother_domain o (s x) = zero\nanother_domain b (s_i n) = n

late : (b : Bit) → U i → El b → ℕ\nlate o u x = zero\nlate b (on n) (suc m) = m\nlate b (on n) zero = n

elsewhere : (b : Bit) → U b → ℕ\nelsewhere o (mk n) = o\nelsewhere b (on n) = n

pattern abbrev off : ℕ → U o\noff n = mk n

by_names : (b : Bit) → U b → ℕ\nby_names b (on n) = n\nby_names b (mk n) = n

early : (b : Bit) → U b → ℕ\nearly o (mk n) = n\nearly b (on n) = n\nearly b (mk zero) = zero

twice : (b : Bit) → U b → ℕ\ntwice o (off n) = n\ntwice b (on n) = n\ntwice i (mk n) = n

another_type : (b : Bit) → W → ℕ\nanother_type o x = zero\nanother_type b (on n) = n

alone : (b : Bit) → U b → ℕ\nalone b (on n) = n

reached : (b : Bit) → U b → Empty → ℕ\nreached b (on n) = elim [ ]

in_part : (b : Bit) → U b → ℕ\nin_part o (mk zero) = zero\nin_part b (on n) = n
"
    ));
    let admitted = "by_clauses by_cases with_a_motive unnamed left_out absurd empty empty_case empty_method forced told_later opened another_domain late";
    for name in admitted.split(' ') {
        assert_eq!(said(&c, name), (Status::Admitted, String::new()), "{name}");
    }
    for (name, words) in [
        ("alone", "what is matched here has the type `U b`"),
        ("reached", "what is matched here has the type `U b`"),
        ("empty_alone", "what is matched here has the type `U b`"),
        ("empty_at_o", "what is matched here has the type `U o`"),
        ("empty_in_part", "This is the case `empty_in_part o (mk"),
        (
            "empty_case_alone",
            "what is matched here has the type `U b`",
        ),
        (
            "empty_method_alone",
            "what is matched here has the type `U b`",
        ),
        ("takes_more", "which is no call of it"),
        ("chosen", "give it as `app {F = …}`"),
        ("opened_apart", "`on` has the type"),
        ("in_part", "what is matched here has the type `U o`"),
        (
            "in_part",
            "`; to name its parts, write it as a case of its own",
        ),
        ("elsewhere", "`o` is not a constructor of `ℕ`"),
        ("by_names", "`on` has the type"),
        ("twice", "clauses 2, 3 all match"),
        ("early", "clauses 2, 3 all match"),
        ("another_type", "what is matched here has the type `W`"),
    ] {
        let (status, said) = said(&c, name);
        assert!(
            status == Status::Rejected && said.contains(words),
            "{name}: {said}"
        );
    }
}

#[test]
fn what_is_no_pattern_is_refused_in_words() {
    for (text, words) in [
        (
            "pattern abbrev U : Unit {0}\nU = tt\n\nit : ℕ → ℕ\nit U = zero",
            "what is matched here has the type `ℕ`",
        ),
        (
            "data D : Type 0 where\n  mk : {n : ℕ} → T Bit n → D\n\npattern abbrev Z : T Bit zero → D\nZ x = mk x\n\nit : D → ℕ\nit d = elim d [ Z x ↦ zero ]",
            "which is no call of it",
        ),
        (
            "data D (A : Type 0) : Type 0 where\n  mk : {n : ℕ} → T Bit n → A → D A\n\npattern abbrev Z : {A : Type 0} → T Bit zero → A → D A\nZ x a = mk x a\n\nit : D Bit → ℕ\nit (Z x a) = zero",
            "which is no call of it",
        ),
        // (the argument is a function where it is declared, and is not applied where it is a `Bit`)
        (
            "data Bx (k : ℕ) (A : Type 0) : Type 0 where\n  bx : A → Bx k A\n\npattern abbrev F : (p : ℕ → ℕ) → Bx (p zero) (ℕ → ℕ)\nF p = bx p\n\nit : Bx zero Bit → ℕ\nit (bx i) = zero\nit (F y) = zero",
            "what is matched here has the type `Bx",
        ),
        (
            "pattern abbrev it : ℕ → T ℕ (suc (suc zero))\nit n = Two n n",
            "Here nothing does: the pattern would match",
        ),
        (
            "abbrev k : Bit → ℕ → ℕ\nk i n = n\nk _ n = suc n\n\ndata I : ℕ → ℕ → Type 0 where\n  same : (n : ℕ) → I n n\n\ndata P : Bit → Type 0 where\n  mk : {b : Bit} (m n : ℕ) → I m (k b m) → P b\n\npattern abbrev it : ℕ → P i\nit n = mk n n (same n)",
            "Here nothing does: the pattern would match",
        ),
        (
            "pattern abbrev P : ℕ → ℕ → ℕ × ℕ\nP a b = (a, b)\n\nit : ℕ × ℕ → ℕ\nit p = elim p [ P a b ↦ a ]",
            "which heads no case",
        ),
        (
            "pattern abbrev it : ℕ → ℕ → ℕ\nit n m = suc n",
            "does not hold argument 2",
        ),
        (
            "pattern abbrev it : ℕ × ℕ → ℕ\nit p = suc p.0",
            "no further than `p.0`",
        ),
        ("pattern abbrev it : ℕ → ℕ\nit n = n", "no further than `n`"),
        (
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∧ r = 1 ] → ℕ\nit r = zero",
            "no further than",
        ),
        (
            "pattern abbrev it : (r : 𝕀) → [ r = 0 ∨ r = 1 ] → ℕ\nit r = zero",
            "no further than",
        ),
        (
            "pattern abbrev mutual\n  it : ℕ\n  it = zero",
            "outside any `mutual` block",
        ),
        (
            "it : T ℕ (suc (suc zero)) → ℕ\nit (Two a) = a",
            "takes 2 here",
        ),
        (
            "mutual\n  it : (b : Bit) → (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ]) → ℕ\n  it Off n = zero\n  it i n = zero\n  other : Bit → ℕ\n  other Off = zero\n  other i = zero",
            "takes 0 here",
        ),
        (
            "record it (b : Bit) : Type 0 where\n  n : (elim b as (λ _. Type 0) [ Off x ↦ ℕ | i ↦ ℕ ])",
            "takes 0 here",
        ),
        // (beside a recursive field)
        (
            "data it : Type 0 where\n  c : ℕ → it\n  p : (x : it) (b : Bit) (r : 𝕀) → it [ r = 0 ↦ c (elim b [ Off ↦ zero ]) | r = 1 ↦ x ]",
            "no case of the `elim` covers",
        ),
        (
            "it : T Bit (suc (suc zero)) → ℕ\nit (Two a b) = zero",
            "what is matched here has the type `T Bit",
        ),
        (
            "abbrev s : ℕ → ℕ\ns n = suc n\n\nit : ℕ → ℕ\nit (s n) = n",
            "nor declared `pattern abbrev`",
        ),
        (
            "s : ℕ → ℕ\ns n = suc n\n\npattern abbrev S : ℕ → ℕ\nunfolding s\nS n = s n\n\nit : ℕ → ℕ\nit zero = zero\nit (S n) = n",
            "name it on this declaration's `unfolding` line",
        ),
    ] {
        let (status, said) = said(&check(text), "it");
        assert!(
            status == Status::Rejected && said.contains(words),
            "{text}: {said}"
        );
    }
}

/// Only where the kernel finds the call equal to the constructors, at the type of their place.
#[test]
fn a_goal_shows_the_name_at_its_own_type() {
    let c = check(
        "it : (P : (A : Type 0) → T A (suc (suc zero)) → Type 0) (t : T ℕ (suc (suc zero))) (u : T Bit (suc (suc zero))) → P ℕ t → P Bit u
it P (Two a b) (Low.cons (x, _) (Low.cons (y, _) None)) = ?",
    );
    let (_, goal) = said(&c, "it");
    assert!(
        goal.starts_with("P ℕ (Two a b) → P Bit ") && goal.contains("(cons "),
        "{goal}"
    );
}

#[test]
fn a_clause_has_the_call_itself() {
    let c = check(
        "mod _ (f : T ℕ (suc (suc zero)) → ℕ) where
  abbrev Same : ℕ → ℕ → Type 0
  Same a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

  by-the-lemma : ((a b : ℕ) → Same (f (Two a b)) zero) → (t : T ℕ (suc (suc zero))) → (n : ℕ) → Same (f t) n → Same n zero
  by-the-lemma e (Two a b) n h = cc (e a b)

  end : (t : T ℕ (suc (suc zero))) → Same (f t) (f t)
  end (Two a b) = λ i. zero

abbrev Of : Bit → Type 0\nOf Off = Unit {0}\nOf i = ℕ

data D : Type 0 where\n  mk : {b : Bit} → Of b → Id Bit Off b → D

pattern abbrev E : D\nE = mk tt refl

told-later : D → ℕ\ntold-later E = zero
",
    );
    assert_eq!(said(&c, "by-the-lemma"), (Status::Admitted, String::new()));
    assert_eq!(said(&c, "told-later"), (Status::Admitted, String::new()));
    let (_, refused) = said(&c, "end");
    assert!(refused.contains("`f (Two a b)`"), "{refused}");
}

#[test]
fn a_refusals_computed_sides_show_the_name() {
    let c = check(
        "abbrev swap : T ℕ (suc (suc zero)) → T ℕ (suc (suc zero))\nswap (Two a b) = Two b (suc a)

t : (a b : ℕ) → Id (T ℕ (suc (suc zero))) (swap (Two a b)) (Two a b)\nt a b = refl

abbrev same : ℕ → ℕ\nsame n = n

pattern abbrev Three : ℕ → ℕ → ℕ → T ℕ (suc (suc (suc zero)))\nThree a b c = Low.cons (a, tt) (Two b c)

data Tag : T ℕ (suc (suc (suc zero))) → ℕ → Type 0 where

inner : (a b : ℕ) → Tag (Three a (same b) a) zero → Tag (Three a b b) (suc zero)\ninner a b x = x

bare : (a b : ℕ) → Tag (Three a b a) zero → Tag (Low.cons (a, tt) (Low.cons (b, tt) (Low.cons (a, tt) None))) (suc zero)\nbare a b x = x",
    );
    for (name, words) in [
        ("t", "are `Two b (suc a)` (the constructor's)"),
        // (an argument that lies under another pattern's call is computed)
        ("inner", "`Tag (Three a b a) 0` (found)"),
        ("bare", "differ only where one has `1` (expected)"),
    ] {
        let (_, said) = said(&c, name);
        assert!(said.contains(words), "{said}");
    }
}

#[test]
fn a_goal_lists_an_argument_at_its_declared_type() {
    let c = check(
        "abbrev Of : Type 0 → Type 0\nOf A = T A zero\n
data Box (A : Type 0) : Type 0 where\n  box : T A zero × Unit {0} → Box A\n
pattern abbrev B : {A : Type 0} → Of A → Box A\nB t = box (t, tt)\n
un : Box Bit → Unit {0}\nun b = tt\n
it : (Q : Unit {0} → Type 0) (b : Box Bit) → Q (un b)\nit Q (B t) = ?",
    );
    let top = c.module("Top").expect("reported");
    let goal = &top.decls.last().expect("a row").goals[0];
    let line =
        |e: &crate::report::Entry| (e.ty.as_ref()).map(|ty| format!("{} : {}", e.name, ty.glued));
    let lines: Vec<_> = goal.context.iter().filter_map(line).collect();
    assert_eq!(lines, ["Q : Unit {0} → Type 0", "t : Of Bit"]);
    assert_eq!(goal.computed, None, "it named the blank that has no line");
}

/// The mark and the body are both read: a user follows either from the cache as it does without.
#[test]
fn a_user_follows_the_mark_and_the_body() {
    let room = Room::new("pattern");
    let low = format!("{LOW}\npattern abbrev pub S : ℕ → ℕ\nS x = suc x\n");
    let in_a_pattern = "from Low use Bit, Off, i\n\nf : Bit → Bit\nf Off = i\nf i = i\n";
    let in_a_call = "from Low use ℕ, zero, suc, S

f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc x)) = f (S x)
";
    for (name, top, body, other) in [
        ("Off", in_a_pattern, "Off = o", "Off = i"),
        ("S", in_a_call, "S x = suc x", "S x = suc (suc x)"),
