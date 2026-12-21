// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The universe that a solution recorded unchecked owes is read off its formers, and the kernel is asked only where they do not say
//! (spec §5.9).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

/// A level-polymorphic `refl`, whose level is still open when a helper's `{B}` is solved by its type; such helpers; and a chain of hypotheses
/// over a state that each step mentions twice, so that the type of the k-th is a small graph and a tree of 2 ^ k.
const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

data P : Tr → Type 0 where
  mkP : (s : Tr) → P s

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

data L {ℓ} (A : Type ℓ) : Type ℓ where
  nl : L A
  cs : A → L A → L A

at-zero : {B : Type 0} → B → B
at-zero b = b

at-any {ℓ} : {B : Type ℓ} → B → B
at-any b = b

seen {ℓ} : {B : Type ℓ} → B → ℕ
seen b = zero

two {ℓ} : {B : Type ℓ} → B → B → ℕ
two a b = zero

ap : {A : Type 0} → (A → ℕ) → A → ℕ
ap f a = f a

empty {ℓ} : (A : Type ℓ) → L A
empty A = nl

abbrev Tel : ℕ → Tr → Type 0
Tel zero s = s ≡ s
Tel (suc n) s = P s → Tel n (node s s)

abbrev To-ℕ : ℕ → Tr → Type 0
To-ℕ zero s = ℕ
To-ℕ (suc n) s = P s → To-ℕ n (node s s)

record Pt (A : Type 0) : Type 1 where
  C : Type 0
  pt : A
  F : ℕ → Type 0

abbrev At : (Tr → Type 0) → ℕ → Tr → Type 0
At E zero s = E s
At E (suc n) s = P s → At E n (node s s)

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

/// `at-zero refl` is a finished, right text. Its `{B}` is solved by `?a ≡ ?a` while `?a` is open, so it owes its universe. Were the kernel asked
/// for the solution's type, then to type `?a` under its whole context it would compare each hypothesis's type with `?a`'s own copy: 2 ^ (depth)
/// steps, which at this depth is past the step limit. The other texts put the same question by the unifier's other roads.
// (not in the audit build: its questions use the declaration's steps, and here they meet the step limit)
#[test]
fn a_helper_at_the_end_of_a_chain_of_hypotheses_stays_cheap() {
    const DEPTH: usize = 26;
    let number = (0..DEPTH).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let hypotheses: Vec<String> = (1..=DEPTH).map(|i| format!("h{i}")).collect();
    let sealed = "\
S {ℓ} : Type ℓ → Type ℓ
S A = L A

sg {ℓ} : (A : Type ℓ) → S A
unfolding S
sg A = nl

at-0 : {B : Type 0} → B → ℕ
at-0 b = zero

pts : Tr → Pt ℕ
pts s = record { C = ℕ; pt = zero; F = λ _. ℕ }

abbrev Pt-ℕ : Type 1
Pt-ℕ = Pt ℕ

abbrev To-Pt : Type 1
To-Pt = Tr → Pt ℕ

abbrev Type-0 : Type 1
Type-0 = Type 0

";
    let admitted = |src: String, what: &'static str| {
        with(&format!("{sealed}{src}"), move |c| {
            assert_eq!(
                status(c, "t"),
                Status::Admitted,
                "{what}: {:?}",
                refused(c, "t")
            );
        });
    };
    let hypotheses = hypotheses.join(" ");
    // the obligation; the same at an open level; at a sealed head; the question before a solution is recorded; the one at a comparison's start
    for (chain, body) in [
        ("Tel", "at-zero refl"),
        ("Tel", "at-any refl"),
        ("To-ℕ", "two (sg _) (sg ℕ)"),
        ("To-ℕ", "ap (λ x. at-0 (empty ℕ)) zero"),
        ("To-ℕ", "seen (at-zero (cs zero nl))"),
    ] {
        let text = format!("t : (s : Tr) → {chain} {number} s\nt = λ s {hypotheses}. {body}\n");
        admitted(text, body);
    }
    // The obligation of a solution with a projection at its head, as `(S ?u).C`: a field of a declared record, of a variable's value and of a
    // definition's; a component of a product; a field that is a family; the record type, and then the variable's whole type, behind a definition.
    // In the last text there is no projection, and the universe at the end of the variable's type stands behind a definition.
    for (binder, bound, end) in [
        ("(S : Tr → Pt ℕ) ", "S ", "(S u).C"),
        ("", "", "(pts u).C"),
        ("(S : Tr → ℕ × Type 0) ", "S ", "(S u).1"),
        ("(S : Tr → Pt ℕ) ", "S ", "(S u).F zero"),
        ("(S : Tr → Pt-ℕ) ", "S ", "(S u).C"),
        ("(S : To-Pt) ", "S ", "(S u).C"),
        ("(S : Tr → Type-0) ", "S ", "S u"),
    ] {
        let text = format!(
            "t : {binder}(x : (u : Tr) → {end}) (s : Tr) → At (λ u. {end}) {number} s\nt = λ {bound}x s {hypotheses}. at-zero (x _)\n"
        );
        admitted(text, end);
    }
    // The obligation under a face that is more than proposition symbols: an equation, and a disjunction, whose clauses are elaborated one at a time.
    for (binder, bound, clauses) in [
        ("(i : 𝕀) → [ i = 0 ]", "i", &["i = 0"][..]),
        (
            "(i : 𝕀) → [ (i = 0) ∨ (i = 1) ]",
            "i",
            &["i = 0", "i = 1"][..],
        ),
    ] {
        let clauses: Vec<String> = (clauses.iter())
            .map(|face| format!("{face} ↦ λ s {hypotheses}. at-zero refl"))
            .collect();
        let text = format!(
            "t : {binder} → (s : Tr) → Tel {number} s\nt {bound} = [ {} ]\n",
            clauses.join(" | ")
        );
        admitted(text, binder);
    }
}

/// Each former says its universe. In each text but `a-head-past-a-proof` the first argument solves `{B}` with a blank open, so that `{B}` owes its
/// universe; the second fills the blank, and the former named stands at the solution's head or inside it. A wrong level is refused, here or by
/// the kernel's check of the declaration. In that one text the head's type has a proof binder, past which its end is a split: there the formers
/// say nothing. The texts after it have a projection at the solution's head, but for the last two, where a variable's type stands behind a definition.
#[test]
fn each_former_says_its_universe() {
    let big = (0..5).fold("(leaf zero)".to_string(), |t, _| format!("(node {t} {t})"));
    let src = format!(
        "\
two-at-zero : {{B : Type 0}} → B → B → ℕ
two-at-zero a b = zero

at-one : {{B : Type 1}} → B → ℕ
at-one b = zero

data Un {{ℓ}} : Type ℓ where
  un : Un

a-universe : ℕ
a-universe = two Un (L ℕ)

from {{ℓ}} : (A : Type ℓ) → L A → ℕ
from A l = zero

the-domain-of-a-function-type : ℕ
the-domain-of-a-function-type = two (from _) (from (Type 0))

into {{ℓ}} : (A : Type ℓ) → ℕ → L A
into A n = nl

its-codomain : ℕ
its-codomain = two (into _) (into (Type 0))

its-codomain-under-its-binder : (Z : ℕ → Type 0) (K : ℕ → Type 3) (J : ℕ → Type 0) (g : (n : ℕ) → ℕ → K n) → ℕ
its-codomain-under-its-binder Z K J g = two (g _) (g zero)

both {{ℓ}} : (A : Type ℓ) → L A × ℕ
both A = (nl, zero)

the-first-field-of-a-product : ℕ
