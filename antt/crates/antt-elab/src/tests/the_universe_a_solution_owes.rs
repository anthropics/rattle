





















































































                "{name}: {:?}",
                "{name}: {:?}",
                "{what}: {:?}",
                refused(c, "t")
                refused(c, name)
                refused(c, name)
                status(c, "t"),
                status(c, name),
                status(c, name),
                Status::Admitted,
                Status::Admitted,
                Status::Admitted,
            "(i : 𝕀) → [ (i = 0) ∨ (i = 1) ]",
            "a-component-of-a-product",
            "a-family-behind-a-definition",
            "a-field-behind-a-definition",
            "a-field-of-a-declared-record",
            "a-field-of-a-field",
            "a-field-of-what-a-definition-gives",
            "a-field-that-is-a-family",
            "a-head-past-a-proof",
            "a-large-field-at-any",
            "a-large-field-at-zero",
            "a-large-path-at-any",
            "a-large-path-at-zero",
            "a-level-with-a-constant",
            "a-path-at-zero",
            "a-small-field-at-zero",
            "a-universe",
            "a-universe-behind-a-definition",
            "a-variable-of-the-telescope",
            "an-extension-type-of-two-dimensions",
            "i",
            "in-both-clauses-at-any",
            "in-one-clause-at-zero",
            "its-codomain",
            "its-codomain-under-its-binder",
            "its-second-field-under-the-first",
            "large-at-any",
            "large-at-zero",
            "small-at-any",
            "small-at-zero",
            "t : {binder} → (s : Tr) → Tel {number} s\nt {bound} = [ {} ]\n",
            "t : {binder}(x : (u : Tr) → {end}) (s : Tr) → At (λ u. {end}) {number} s\nt = λ {bound}x s {hypotheses}. at-zero (x _)\n"
            "the-domain-of-a-function-type",
            "the-first-field-of-a-product",
            "two-level-arguments",
            "under-a-dimension-bound-late-at-any",
            "under-a-dimension-bound-late-at-zero",
            "under-a-false-face-at-zero",
            "under-a-let",
            "under-an-equation-at-any",
            "under-an-equation-at-zero",
            "under-faces-false-together-at-zero",
            &["i = 0", "i = 1"][..],
            );
            );
            );
            .collect();
            .map(|face| format!("{face} ↦ λ s {hypotheses}. at-zero refl"))
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{name}");
            assert_eq!(status(c, name), Status::Rejected, "{name}");
            clauses.join(" | ")
        "\
        (
        ("", "", "(pts u).C"),
        ("(i : 𝕀) → [ i = 0 ]", "i", &["i = 0"][..]),
        ("(S : To-Pt) ", "S ", "(S u).C"),
        ("(S : Tr → Pt ℕ) ", "S ", "(S u).C"),
        ("(S : Tr → Pt ℕ) ", "S ", "(S u).F zero"),
        ("(S : Tr → Pt-ℕ) ", "S ", "(S u).C"),
        ("(S : Tr → Type-0) ", "S ", "S u"),
        ("(S : Tr → ℕ × Type 0) ", "S ", "(S u).1"),
        ("Tel", "at-any refl"),
        ("Tel", "at-zero refl"),
        ("To-ℕ", "ap (λ x. at-0 (empty ℕ)) zero"),
        ("To-ℕ", "seen (at-zero (cs zero nl))"),
        ("To-ℕ", "two (sg _) (sg ℕ)"),
        ),
        );
        );
        ] {
        ] {
        ] {
        admitted(text, binder);
        admitted(text, body);
        admitted(text, end);
        for name in [
        for name in [
        for name in [
        let clauses: Vec<String> = (clauses.iter())
        let text = format!(
        let text = format!(
        let text = format!("t : (s : Tr) → {chain} {number} s\nt = λ s {hypotheses}. {body}\n");
        with(&format!("{sealed}{src}"), move |c| {
        }
        }
        }
        });
    );
    // definition's; a component of a product; a field that is a family; the record type, and then the variable's whole type, behind a definition.
    // In the last text there is no projection, and the universe at the end of the variable's type stands behind a definition.
    // The obligation of a solution with a projection at its head, as `(S ?u).C`: a field of a declared record, of a variable's value and of a
    // The obligation under a face that is more than proposition symbols: an equation, and a disjunction, whose clauses are elaborated one at a time.
    // the obligation; the same at an open level; at a sealed head; the question before a solution is recorded; the one at a comparison's start
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
    c.decls.iter().find(|d| d.name == name).expect(name).status
    const DEPTH: usize = 26;
    d.errors.iter().map(|e| e.kind.clone()).collect()
    for (binder, bound, clauses) in [
    for (binder, bound, end) in [
    for (chain, body) in [
    let admitted = |src: String, what: &'static str| {
    let big = (0..5).fold("(leaf zero)".to_string(), |t, _| format!("(node {t} {t})"));
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let hypotheses = hypotheses.join(" ");
    let hypotheses: Vec<String> = (1..=DEPTH).map(|i| format!("h{i}")).collect();
    let number = (0..DEPTH).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let sealed = "\
    let src = "\
    let src = format!(
    let src = format!("{PRELUDE}{src}");
    with(&src, |c| {
    with(src, |c| {
    }
    }
    }
    });
    });
    };
  aw : Type a → B → W A B
  C : Type 0
  Car : Type 1
  Car : Type ℓ
  cs : A → L A → L A
  dc : Type 0 → A → Dc A
  de : Dc A
  el : A
  F : ℕ → Type 0
  Fam : Car → Type ℓ
  leaf : ℕ → Tr
  mkP : (s : Tr) → P s
  nl : L A
  node : Tr → Tr → Tr
  nw : W A B
  pt : A
  suc : ℕ → ℕ
  un : Un
  zero : ℕ
"
";
";
";
#[test]
#[test]
#[test]
// (not in the audit build: its questions use the declaration's steps, and here they meet the step limit)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (spec §5.9).
//! The universe that a solution recorded unchecked owes is read off its formers, and the kernel is asked only where they do not say
/// `at-zero refl` is a finished, right text. Its `{B}` is solved by `?a ≡ ?a` while `?a` is open, so it owes its universe. Were the kernel asked
/// `{B : Type 0}`, and decides the level at `{B : Type ℓ}`. (A wrong level there would be refused by the kernel's check of the declaration.)
/// A level-polymorphic `refl`, whose level is still open when a helper's `{B}` is solved by its type; such helpers; and a chain of hypotheses
/// Each former says its universe. In each text but `a-head-past-a-proof` the first argument solves `{B}` with a blank open, so that `{B}` owes its
/// for the solution's type, then to type `?a` under its whole context it would compare each hypothesis's type with `?a`'s own copy: 2 ^ (depth)
/// over a state that each step mentions twice, so that the type of the k-th is a small graph and a tree of 2 ^ k.
/// say nothing. The texts after it have a projection at the solution's head, but for the last two, where a variable's type stands behind a definition.
/// So too under a face: an equation, one on a dimension that is bound after the hypotheses, and one clause of two. The last two texts stand under faces
/// steps, which at this depth is past the step limit. The other texts put the same question by the unifier's other roads.
/// that cannot hold. Such a body is not elaborated at all, so no universe is asked about, and the texts check only that it stays admitted.
/// the kernel's check of the declaration. In that one text the head's type has a proof binder, past which its end is a split: there the formers
/// universe; the second fills the blank, and the former named stands at the solution's head or inside it. A wrong level is refused, here or by
/// What the formers say is held to what the metavariable's type wants: a solution in `Type 1` is refused at
a-component-of-a-product : (Z : ℕ → Type 0) (M : ℕ → ℕ × Type 3) (g : (n : ℕ) → (M n).1) → ℕ
a-component-of-a-product Z M g = two (g _) (g zero)
a-family-behind-a-definition : (Z : ℕ → Type 0) (K : Fam-2) (g : (n : ℕ) → K n) → ℕ
a-family-behind-a-definition Z K g = two (g _) (g zero)
a-field-behind-a-definition : (M : ℕ → Str-1) (g : (n : ℕ) → (M n).Car) → ℕ
a-field-behind-a-definition M g = two (g _) (g zero)
a-field-of-a-declared-record : (Z : ℕ → Type 0) (M : ℕ → Str (Type 1)) (g : (n : ℕ) → (M n).Car) → ℕ
a-field-of-a-declared-record Z M g = two (g _) (g zero)
a-field-of-a-field : (M : ℕ → ℕ × Str (Type 1)) (g : (n : ℕ) → (M n).1.Car) → ℕ
a-field-of-a-field M g = two (g _) (g zero)
a-field-of-what-a-definition-gives : (g : (n : ℕ) → (str n).Car) → ℕ
a-field-of-what-a-definition-gives g = two (g _) (g zero)
a-field-that-is-a-family : (M : ℕ → Str (Type 1)) (c : (n : ℕ) → (M n).Car) (g : (n : ℕ) → (M n).Fam (c n)) → ℕ
a-field-that-is-a-family M c g = two (g _) (g zero)
a-head-past-a-proof : (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (g : (n : ℕ) → Ds i n) → ℕ
a-head-past-a-proof i g = seen (g zero)
a-large-field-at-any : (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → ℕ
a-large-field-at-any M g = two (g _) (g zero)
a-large-field-at-zero : (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → ℕ
a-large-field-at-zero M g = both-at-zero (g _) (g zero)
a-large-path-at-any : ℕ
a-large-path-at-any = seen (at-any (refl {a = Tr}))
a-large-path-at-zero : ℕ
a-large-path-at-zero = seen (at-zero (refl {a = Tr}))
a-level-with-a-constant : ℕ
a-level-with-a-constant = two (dd _) (dd ℕ)
a-path-at-zero : ℕ
a-path-at-zero = seen (at-zero (refl {a = zero}))
a-small-field-at-zero : (M : ℕ → Pt ℕ) (g : (n : ℕ) → (M n).C) → ℕ
a-small-field-at-zero M g = both-at-zero (g _) (g zero)
a-universe : ℕ
a-universe = two Un (L ℕ)
a-universe-behind-a-definition : (Z : ℕ → Type 0) (K : ℕ → Type-2) (g : (n : ℕ) → K n) → ℕ
a-universe-behind-a-definition Z K g = two (g _) (g zero)
a-variable-of-the-telescope : (H : ℕ → Type 2) (F : ℕ → Type 0) (K : ℕ → Type 2) (g : (n : ℕ) → F n) → ℕ
a-variable-of-the-telescope H F K g = two-at-zero (g _) (g zero)
abbrev At : (Tr → Type 0) → ℕ → Tr → Type 0
abbrev Fam-2 : Type 3
abbrev Pt-ℕ : Type 1
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev Str-1 : Type 3
abbrev Tel : ℕ → Tr → Type 0
abbrev To-Pt : Type 1
abbrev To-ℕ : ℕ → Tr → Type 0
abbrev Type-0 : Type 1
abbrev Type-2 : Type 3
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
an-extension-type-of-two-dimensions : (Z : ℕ → Type 0) (K : ℕ → Type 3) (J : ℕ → Type 0) (g : (n : ℕ) → (i j : 𝕀) → K n [ ]) → ℕ
an-extension-type-of-two-dimensions Z K J g = two (g _) (g zero)
ap : {A : Type 0} → (A → ℕ) → A → ℕ
ap f a = f a
At E (suc n) s = P s → At E n (node s s)
At E zero s = E s
at-0 : {B : Type 0} → B → ℕ
at-0 b = zero
at-any b = b
at-any {ℓ} : {B : Type ℓ} → B → B
at-one : {{B : Type 1}} → B → ℕ
at-one b = zero
at-zero : {B : Type 0} → B → B
at-zero b = b
both A = (nl, zero)
both {{ℓ}} : (A : Type ℓ) → L A × ℕ
both-at-zero : {B : Type 0} → B → B → ℕ
both-at-zero a b = zero
const PRELUDE: &str = "\
data Dc {{ℓ}} (A : Type ℓ) : Type (ℓ ⊔ 1) where
data L {ℓ} (A : Type ℓ) : Type ℓ where
data P : Tr → Type 0 where
data Tr : Type 0 where
data Un {{ℓ}} : Type ℓ where
data W {{a b}} (A : Type a) (B : Type b) : Type (b ⊔ (a + 1)) where
data ℕ : Type 0 where
dd A = de
dd {{ℓ}} : (A : Type ℓ) → Dc A
Ds : (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → ℕ → [ i = 0 ↦ Type 0 | i = 1 ↦ Type 0 ]
Ds i n = [ i = 0 ↦ ℕ | i = 1 ↦ ℕ ]
empty A = nl
empty {ℓ} : (A : Type ℓ) → L A
Fam-2 = ℕ → Type 2
fn a_helper_at_the_end_of_a_chain_of_hypotheses_stays_cheap() {
fn a_solution_in_another_universe_is_refused_and_an_open_level_is_decided() {
fn each_former_says_its_universe() {
fn refused(c: &Checked, name: &str) -> Vec<EK> {
fn status(c: &Checked, name: &str) -> Status {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
from A l = zero
from {{ℓ}} : (A : Type ℓ) → L A → ℕ
in-both-clauses-at-any : (i : 𝕀) (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ (i = 0) ∨ (i = 1) ] → ℕ
in-both-clauses-at-any i M g = [ i = 0 ↦ two (g _) (g zero) | i = 1 ↦ two (g _) (g zero) ]
in-one-clause-at-zero : (i : 𝕀) (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ (i = 0) ∨ (i = 1) ] → ℕ
in-one-clause-at-zero i M g = [ i = 0 ↦ two (g _) (g zero) | i = 1 ↦ both-at-zero (g _) (g zero) ]
infix 4 ◌≡◌
into A n = nl
into {{ℓ}} : (A : Type ℓ) → ℕ → L A
its-codomain : ℕ
its-codomain = two (into _) (into (Type 0))
its-codomain-under-its-binder : (Z : ℕ → Type 0) (K : ℕ → Type 3) (J : ℕ → Type 0) (g : (n : ℕ) → ℕ → K n) → ℕ
its-codomain-under-its-binder Z K J g = two (g _) (g zero)
its-second-field-under-the-first : (K : ℕ → Type 3) (J : ℕ → Type 0) (g : (n : ℕ) → ℕ × K n) → ℕ
its-second-field-under-the-first K J g = two (g _) (g zero)
large-at-any : ℕ
large-at-any = seen (at-any (cs Tr nl))
large-at-zero : ℕ
large-at-zero = seen (at-zero (cs Tr nl))
mkw A B = nw
mkw {{a b}} : (A : Type a) (B : Type b) → W A B
Pt-ℕ = Pt ℕ
pts : Tr → Pt ℕ
pts s = record { C = ℕ; pt = zero; F = λ _. ℕ }
record Big : Type 2 where
record Pt (A : Type 0) : Type 1 where
record Str {{ℓ}} (A : Type ℓ) : Type (ℓ + 1) where
refl {a = a} = λ _. a
S A = L A
S {ℓ} : Type ℓ → Type ℓ
seen b = zero
seen {ℓ} : {B : Type ℓ} → B → ℕ
sg A = nl
sg {ℓ} : (A : Type ℓ) → S A
small-at-any : ℕ
small-at-any = seen (at-any (cs zero nl))
small-at-zero : ℕ
small-at-zero = seen (at-zero (cs zero nl))
str : ℕ → Str (Type 1)
str n = record {{ el = Type 0; Car = Type 1; Fam = λ _. Type 1 }}
Str-1 = Str (Type 1)
Tel (suc n) s = P s → Tel n (node s s)
Tel zero s = s ≡ s
the-domain-of-a-function-type : ℕ
the-domain-of-a-function-type = two (from _) (from (Type 0))
the-first-field-of-a-product : ℕ
the-first-field-of-a-product = two (both _) (both (Type 0))
To-Pt = Tr → Pt ℕ
To-ℕ (suc n) s = P s → To-ℕ n (node s s)
To-ℕ zero s = ℕ
two a b = zero
two {ℓ} : {B : Type ℓ} → B → B → ℕ
two-at-zero : {{B : Type 0}} → B → B → ℕ
two-at-zero a b = zero
two-level-arguments : ℕ
two-level-arguments = two (mkw _ _) (mkw (Type 0) ℕ)
Type-0 = Type 0
Type-2 = Type 2
under-a-dimension-bound-late-at-any : (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) (j : 𝕀) → [ j = 0 ] → ℕ
under-a-dimension-bound-late-at-any M g j = [ j = 0 ↦ two (g _) (g zero) ]
under-a-dimension-bound-late-at-zero : (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) (j : 𝕀) → [ j = 0 ] → ℕ
under-a-dimension-bound-late-at-zero M g j = [ j = 0 ↦ both-at-zero (g _) (g zero) ]
under-a-false-face-at-zero : (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ 0 = 1 ] → ℕ
under-a-false-face-at-zero M g = both-at-zero (g _) (g zero)
under-a-let : (F : Tr → Tr → Type 0) (G : Tr → Tr → Type 1) (g : (s : Tr) → G s s) → ℕ
under-a-let F G g = ap (λ x. at-one (g {big})) zero
under-an-equation-at-any : (i : 𝕀) (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ i = 0 ] → ℕ
under-an-equation-at-any i M g = [ i = 0 ↦ two (g _) (g zero) ]
under-an-equation-at-zero : (i : 𝕀) (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ i = 0 ] → ℕ
under-an-equation-at-zero i M g = [ i = 0 ↦ both-at-zero (g _) (g zero) ]
under-faces-false-together-at-zero : (i : 𝕀) → [ i = 0 ] → (M : ℕ → Big) (g : (n : ℕ) → (M n).Car) → [ i = 1 ] → ℕ
under-faces-false-together-at-zero i M g = both-at-zero (g _) (g zero)
unfolding S
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
