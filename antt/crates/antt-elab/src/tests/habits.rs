// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of what is written so elsewhere ([`crate::habits`]): it is well formed, each spelling's refusal says antt's way, what a
//! hint says to write is admitted, and a hint stands only where it has something to say.

use crate::habits::{NAMES, OPENERS, SLIPS, STRAYS, Slip, WAYS};
use crate::habits::{of_a_slip, way, way_of_a_name, way_of_a_stray};
use crate::session::{CheckOptions, Checked, check_file_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pair (A B : Type 0) : Type 0 where
  fst : A
  snd : B

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

";

fn check(header: &str, text: &str) -> Checked {
    let src = format!("{header}{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            },
        )
    })
}

/// All that the check of `text` says in refusal.
fn said(text: &str) -> String {
    let c = check("", text);
    let of_decls = c.decls.iter().flat_map(|d| &d.errors);
    (c.stopped.iter().chain(of_decls))
        .map(|e| e.words().into_owned())
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn the_table_is_well_formed() {
    let mut seen = crate::hash::Set::<&str>::default();
    for (spellings, _) in WAYS.iter().chain(NAMES) {
        assert!(!spellings.is_empty());
        for s in *spellings {
            assert!(seen.insert(*s), "`{s}` stands twice");
        }
    }
    for o in OPENERS {
        assert!(
            seen.contains(o),
            "`{o}` opens a form and is not in the table"
        );
    }
    let of_slips = SLIPS.iter().map(|s| s.1);
    for way in (WAYS.iter().chain(NAMES).map(|w| w.1))
        .chain(STRAYS.iter().map(|s| s.1))
        .chain(of_slips)
    {
        // a clause that can follow "…; " and "(note: …)", and that shows what to write
        let first = way.chars().next().expect("words");
        assert!(first == '`' || first.is_lowercase(), "{way}");
        assert!(!way.ends_with('.'), "{way}");
        let ticks = way.matches('`').count();
        assert!(ticks >= 2 && ticks % 2 == 0, "{way}");
    }
}

/// Each spelling, written where a term is expected, is refused, and the refusal goes on with antt's way.
#[test]
fn a_refusal_at_each_spelling_says_antts_way() {
    for (spellings, way) in WAYS.iter().chain(NAMES) {
        for s in *spellings {
            let said = said(&format!("t : ℕ\nt = {s}\n"));
            assert!(said.contains(way), "`{s}`: {said}");
        }
    }
}

/// For each hint, by its first spelling, a text that does what the hint says to write: it is admitted. So a hint cannot outlive the
/// syntax that it shows. Four want a second module, and other tests hold them: a `mod` line (`tests/visibility.rs`); `V`, `vin` and
/// `vproj`, whose equivalence is a library's (`docs/primer/src/Cubes.antt`, which `crates/antt/tests/primer.rs` checks); and `grind` and the line for `arith` (`crates/antt/tests/grind.rs`).
#[test]
fn what_a_hint_says_to_write_is_admitted() {
    let texts: &[(&str, &str, &str)] = &[
        ("->", "", "f : ℕ → ℕ\nf n = n\n"),
        (
            "=>",
            "",
            "f : ℕ → ℕ\nf = λ x. elim x [ zero ↦ zero | suc n ↦ n ]\n",
        ),
        ("fun", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        ("λx", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        ("\\", "", "f : ℕ → ℕ\nf = λ x. x\n"),
        (
            "∀",
            "",
            "f : (x : ℕ) → ℕ\nf x = x\n\ng : (i : 𝕀) → ℕ [ ∀ j. i = 0 ∨ j = 0 ↦ zero ]\ng i = zero\n",
        ),
        (
            "Set",
            "",
            "A : Type 1\nA = Type 0\n\nB {ℓ} : Type ℓ → Type ℓ\nB X = X\n",
        ),
        ("Level", "", "f {ℓ} : Type ℓ → Type ℓ\nf A = A\n"),
        (
            "lsuc",
            "",
            "U {ℓ} : Type (ℓ + 1)\nU = Type ℓ\n\nP {ℓ κ} : Type ℓ → Type κ → Type (ℓ ⊔ κ)\nP A B = A × B\n",
        ),
        (
            "by",
            "",
            "r : (n m : ℕ) → n ≡ m → suc n ≡ suc m\nr n m p = rw p\n\ns : (n m : ℕ) → n ≡ m → suc n ≡ suc m\ns n m p = simp p\n\nq : (P : ℕ → Type 0) → P zero → P zero\nq P h = search\n",
        ),
        (
            "begin",
            "",
            "infixr 2 ◌≡⟨◌⟩◌\ninfix 3 ◌∎\n◌≡⟨◌⟩◌ : (a : ℕ) {b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\na ≡⟨ p ⟩ q = rw p q\n\n◌∎ : (a : ℕ) → a ≡ a\na ∎ = λ _. a\n\nt : (a b : ℕ) → a ≡ b → a ≡ b\nt a b p = a ≡⟨ p ⟩ b ≡⟨ (λ _. b) ⟩ b ∎\n",
        ),
        ("sorry", "", "f : ℕ\nf = ?\n"),
        (
            "match",
            "",
            "f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ m ]\n\ng : ℕ → ℕ\ng zero = zero\ng (suc m) = m\n",
        ),
        (
            "with",
            "",
            "f : ℕ → ℕ\nf n = go (suc n)\n  where\n    go : ℕ → ℕ\n    go zero = zero\n    go (suc m) = m\n",
        ),
        (
            "rewrite",
            "",
            "r : (n m : ℕ) (P : ℕ → Type 0) → n ≡ m → P m → P n\nr n m P e t = rw e t\n",
        ),
        (
            "only",
            "",
            "r : (a b c : ℕ) (f : a ≡ c → ℕ) → a ≡ b → b ≡ c → ℕ\nr a b c f p q = f (cc only (p, q))\n",
        ),
        (
            "[x]",
            "",
            "r : (a b c : ℕ) → a ≡ b → b ≡ c → suc a ≡ suc c\nr a b c p q = rw (p, q)\n\nf : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc m ↦ m ]\n",
        ),
        (
            "←x",
            "",
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n\n◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (← zero)\n",
        ),
        ("Σ", "", "P : Type 0\nP = (x : ℕ) × (x ≡ x)\n"),
        (
            "∧",
            "",
            "P : Type 0\nP = ℕ × ℕ\n\ng : (i j : 𝕀) → ℕ [ i = 0 ∧ j = 0 ↦ zero ]\ng i j = zero\n",
        ),
        (
            "&&",
            "",
            "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\ninfixl 3 ◌&&◌\n◌&&◌ : Bool → Bool → Bool\ntrue && b = b\nfalse && b = false\n\nt : Bool\nt = true && false\n\nP : Type 0\nP = ℕ × ℕ\n",
        ),
        (
            "∨",
            "",
            "data ◌⊎◌ (A B : Type 0) : Type 0 where\n  inl : A → ◌⊎◌ A B\n  inr : B → ◌⊎◌ A B\ninfixr 1 ◌⊎◌\n\nP : Type 0\nP = ℕ ⊎ ℕ\n\ng : (i : 𝕀) → ℕ [ i = 0 ∨ i = 1 ↦ zero ]\ng i = zero\n",
        ),
        (
            "||",
            "",
            "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\ninfixl 2 ◌||◌\n◌||◌ : Bool → Bool → Bool\ntrue || b = true\nfalse || b = b\n\nt : Bool\nt = true || false\n\ndata Either (A B : Type 0) : Type 0 where\n  inl : A → Either A B\n  inr : B → Either A B\n\ninfixr 2 ◌∨₁◌\nabbrev ◌∨₁◌ : Type 0 → Type 0 → Type 0\nA ∨₁ B = ∥ Either A B ∥₁\n\nP : Type 0\nP = ℕ ∨₁ ℕ\n",
        ),
        (
            "⟨",
            "",
            "p : ℕ × ℕ\np = (zero , zero)\n\nq : Pair ℕ ℕ\nq = record { fst = zero; snd = zero }\n",
        ),
        (":=", "", "f : ℕ → ℕ\nf x = let y = x in y\n"),
        (
            "::",
            "",
            "data List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\ninfixr 5 ◌∷◌\n\nl : List ℕ\nl = zero ∷ []\n",
        ),
        (
            "==",
            "",
            "E : ℕ → ℕ → Type 0\nE a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nF : ℕ → ℕ → Type 0\nF a b = a ≡ b\n",
        ),
        (
            "·",
            "",
            "infixr 30 ◌∙◌\n◌∙◌ : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\np ∙ q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. p 0 | i = 1 ↦ j. q j ]\n\nt : (a b : ℕ) → a ≡ b → b ≡ a → a ≡ a\nt a b p q = p ∙ q\n",
        ),
        ("!=", "", "D : ℕ → ℕ → Type 0\nD a b = ¬ (a ≡ b)\n"),
        (
            "<=",
            "",
            "infix 4 ◌≤◌ ◌<◌\ndata ◌≤◌ : ℕ → ℕ → Type 0 where\n  zero-le : {n : ℕ} → zero ≤ n\n  suc-le-suc : {n m : ℕ} → n ≤ m → suc n ≤ suc m\n\nabbrev ◌<◌ : ℕ → ℕ → Type 0\nn < m = suc n ≤ m\n\nP : ℕ → ℕ → Type 0\nP a b = (a ≤ b) × (a < b)\n",
        ),
        ("def", "", "f : ℕ → ℕ\nf x = x\n"),
        ("inductive", "", "data T : Type 0 where\n  c : ℕ → T\n"),
        ("structure", "", "record R : Type 0 where\n  f : ℕ\n"),
        (
            "Instance",
            "",
            "record Monoid (A : Type 0) : Type 0 where\n  unit : A\n\ninstance m : Monoid ℕ\nm = record { unit = zero }\n\nf : {A : Type 0} ⦃m : Monoid A⦄ → A\nf ⦃m⦄ = m.unit\n",
        ),
        (
            "postulate",
            "",
            "f : {A B : Type 0} (h : A) → (A → B) → B\nf h g = g h\n\naxiom k : ℕ\n",
        ),
        ("variable", "", "mod _ (x : ℕ) where\n  f : ℕ\n  f = x\n"),
        (
            "private",
            "",
            "pub T : Type 1\nT = Type 0\n\nf : ℕ\nf = zero\n\ne : f ≡ zero\nunfolding f\ne = λ _. zero\n",
        ),
        (
            "end",
            "",
            "mod _ (x : ℕ) where\n  f : ℕ\n  f = x\n\ng : ℕ\ng = zero\n",
        ),
        (
            "import",
            "from Prim.Axiom use Lem, Ac\n\n",
            "f : ℕ\nf = zero\n",
        ),
        (
            "notation",
            "",
            "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\nt : ℕ\nt = zero + zero\n",
        ),
        ("field", "", "record R : Type 0 where\n  f : ℕ\n  g : ℕ\n"),
        (
            "constructor",
            "",
            "record R : Type 0 where\n  f : ℕ\n\nr : R\nr = record { f = zero }\n",
        ),
        ("/-", "", "-- a comment\n{- another -}\nf : ℕ\nf = zero\n"),
        ("$", "", "f : ℕ\nf = suc (suc zero)\n"),
        ("5u32", "", "t : ℕ\nt = 5\n"),
        (
            "-5",
            "",
            "data ℤ : Type 0 where\n  pos : ℕ → ℤ\n\nneg_ℤ : ℤ → ℤ\nneg_ℤ k = k\n\nt : ℤ\nt = neg_ℤ (pos 5)\n",
        ),
        ("'a'", "", "t : ℕ\nt = 97\n"),
        (
            "b\"a\"",
            "",
            "data L : Type 0 where\n  [] : L\n  ◌∷◌ : ℕ → L → L\n  infixr 5 ◌∷◌\n\nt : L\nt = b'a' ∷ b'b' ∷ []\n",
        ),
        (
            "fst",
            "",
            "a : ℕ × ℕ → ℕ\na p = p.0\n\nb : ℕ × ℕ → ℕ\nb p = p.1\n\nc : Pair ℕ ℕ → ℕ\nc r = r.fst\n",
        ),
        (
            "<-",
            "",
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a ← zero\n  a\n\nu : ℕ\nu = do suc (← zero)\n\nr : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n",
        ),
        (
            "←",
            "",
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (← p)\n",
        ),
        ("have", "", "f : ℕ → ℕ\nf n = let h : ℕ = suc n in h\n"),
        ("the", "", "f : ℕ → ℕ\nf n = let x : ℕ = suc n in x\n"),
        (
            "()",
            "",
            "u : Unit {0}\nu = tt\n\nabs : ⊥ → ℕ\nabs = elim [ ]\n",
        ),
        ("⊤", "", "u : Unit {0}\nu = tt\n"),
        ("False", "", "f : ⊥ → ℕ\nf e = absurd e\n"),
        (
            "isProp",
            "",
            "P : Type 0 → Type 0\nP A = IsProp A × IsSet A\n",
        ),
        (
            "i0",
            "",
            "f : (𝕀 → ℕ) → ℕ\nf p = p 0\n\ng : (𝕀 → ℕ) → ℕ\ng p = p 1\n",
        ),
        (
            "~",
            "",
            "f : (𝕀 → ℕ) → 𝕀 → ℕ\nf p i = p i\n\nsym : {a b : ℕ} → a ≡ b → b ≡ a\nsym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ k. p k | i = 1 ↦ _. a ]\n\nback : {a b : ℕ} → a ≡ b → b ≡ a\nback p = sym p\n",
        ),
        (
            "hcomp",
            "",
            "then : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nthen {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n\nalso : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nalso {a = a} p q = λ i. com 0 1 (_. ℕ) (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n\nfiller : {a b c : ℕ} → a ≡ b → b ≡ c → 𝕀 → 𝕀 → ℕ\nfiller {a = a} p q j i = hcom 0 j (p i) [ i = 0 ↦ _. a | i = 1 ↦ k. q k ]\n",
        ),
        (
            "transp",
            "",
            "move : (A : 𝕀 → Type 0) → A 0 → A 1\nmove A a = coe 0 1 (k. A k) a\n",
        ),
        (
            "Partial",
            "",
            "f : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ\nf φ u = zero\n\ng : (φ : 𝔽) → [ φ ] → ℕ\ng φ = zero\n",
        ),
    ];
    for (spellings, way) in WAYS {
        let first = spellings[0];
        let Some((_, header, text)) = texts.iter().find(|t| t.0 == first) else {
            assert!(
                matches!(first, "namespace" | "Glue" | "decide" | "arith"),
                "no text for: {way}"
            );
            continue;
        };
        let c = check(header, text);
        let fine = c.stopped.is_none()
            && (c.decls.iter()).all(|d| d.errors.is_empty() && d.obligations.is_empty());
        assert!(
            fine,
            "{way}\n{text}{:?}\n{:?}",
            c.stopped,
            c.decls.iter().flat_map(|d| &d.errors).collect::<Vec<_>>()
        );
    }
    assert!(texts.iter().all(|t| WAYS.iter().any(|w| w.0[0] == t.0)));
}

/// Texts as somebody might first write them, each with the spelling whose hint it is told.
#[test]
fn what_is_written_so_elsewhere_is_told_antts_way() {
    for (text, spelling) in [
        ("f : ℕ -> ℕ\nf n = n\n", "->"),
        ("f : ℕ → ℕ\nf = fun x => x\n", "fun"),
        ("f : ℕ → ℕ\nf = fun x ↦ x\n", "fun"),
        ("f : ℕ → ℕ\nf = λn. n\n", "λx"),
        (
            "r : (n m : ℕ) → n ≡ m → suc n ≡ suc m\nr n m p = rw [p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw [←p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw [← p]\n",
            "[x]",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw ←p\n",
            "←x",
        ),
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw ← p\n",
            "←",
        ),
        // (a nested action set tight, as Lean allows it)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (←zero)\n",
            "←x",
        ),
        ("f : ℕ → ℕ\nf = λn.n\n", "λx"),
        ("f : ℕ → ℕ\nf = λ n => n\n", "=>"),
        (
            "f : ℕ → ℕ\nf n = elim n [ zero => zero | suc m => m ]\n",
            "=>",
        ),
        ("f : ℕ → ℕ\nf = \\n. n\n", "\\"),
        ("f : ℕ → ℕ\nf = \\x -> x\n", "\\"),
        ("f : ∀ (n : ℕ) → ℕ\nf n = n\n", "∀"),
        ("f : ∀ {n : ℕ} → ℕ\nf = zero\n", "∀"),
        ("f : forall (n : ℕ), ℕ\nf n = n\n", "forall"),
        ("f : Π (n : ℕ), ℕ\nf n = n\n", "Π"),
        ("Id : Set → Set\nId A = A\n", "Set"),
        ("P : Prop\nP = ℕ\n", "Prop"),
        ("data T : Set where\n  a : T\n", "Set"),
        ("Id : {ℓ : Level} → Type ℓ → Type ℓ\nId A = A\n", "Level"),
        ("f : ℕ → ℕ\nf n := n\n", ":="),
        ("f : ℕ → ℕ\nf n = let m := n in m\n", ":="),
        ("f : ℕ → ℕ\nf n = let m : ℕ := n; m\n", ":="),
        ("f :: ℕ → ℕ\nf n = n\n", "::"),
        ("def f (n : ℕ) : ℕ := n\n", "def"),
        ("theorem t : ℕ := zero\n", "theorem"),
        ("Definition f (n : ℕ) : ℕ := n.\n", "Definition"),
        ("Fixpoint f (n : ℕ) : ℕ := n.\n", "Fixpoint"),
        ("inductive T where\n  | a : T\n  | b : T\n", "inductive"),
        ("Inductive T : Type := a : T | b : T.\n", "Inductive"),
        ("structure S where\n  x : ℕ\n", "structure"),
        ("class C (A : Type 0) where\n  x : A\n", "class"),
        ("postulate\n  ax : ℕ\n", "postulate"),
        ("variable (n : ℕ)\n", "variable"),
        ("namespace Foo\nf : ℕ\nf = zero\nend Foo\n", "namespace"),
        ("section\nf : ℕ\nf = zero\nend\n", "section"),
        ("notation \"x\" => zero\n", "notation"),
        ("import Lib2\n", "import"),
        ("open import Lib2\n", "import"),
        ("Require Import Lib2.\n", "Require"),
        ("record R : Type 0 where\n  field\n    x : ℕ\n", "field"),
        ("record R : Type 0 where\n  field\n    fun : ℕ\n", "field"),
        ("private\n  variable\n    n : ℕ\n", "private"),
        ("f : ℕ → ℕ\nf n rewrite n | n = n\n", "rewrite"),
        (
            "infixl 6 ◌-◌\n◌-◌ : ℕ → ℕ → ℕ\na - b = a\n\nt : ℕ\nt = suc (-3)\n",
            "-5",
        ),
        (
            "record R : Type 0 where\n  constructor mk\n  x : ℕ\n",
            "constructor",
        ),
        (
            "f : ℕ → ℕ\nf n with n\n... | zero = zero\n... | suc m = m\n",
            "...",
        ),
        (
            "f : ℕ → ℕ\nf n = match n with\n  | zero => zero\n  | suc m => m\n",
            "match",
        ),
        (
            "f : ℕ → ℕ\nf n = case n of λ { zero → zero ; (suc m) → m }\n",
            "case",
        ),
        (
            "f : ℕ → ℕ\nf n = case n of\n  zero → zero\n  suc m → m\n",
            "case",
        ),
        ("P : Type 0\nP = Σ ℕ (λ n. ℕ)\n", "Σ"),
        ("P : Type 0\nP = Σ (n : ℕ) , ℕ\n", "Σ"),
        ("P : Type 0\nP = Σ[ n ∈ ℕ ] ℕ\n", "Σ["),
        ("P : Type 0\nP = ∃[ n ] ℕ\n", "∃["),
        ("P : Type 0\nP = ∃ n , ℕ\n", "∃"),
        ("P : Type 0\nP = exists n , ℕ\n", "exists"),
        ("P : Type 0\nP = ℕ ∧ ℕ\n", "∧"),
        ("P : Type 0\nP = ℕ ∨ ℕ\n", "∨"),
        ("f : Pair ℕ ℕ → ℕ\nf p = fst p\n", "fst"),
        ("p : ℕ × ℕ → ℕ\np x = proj₁ x\n", "proj₁"),
        ("abs : ⊥ → ℕ\nabs ()\n", "()"),
        ("g : ℕ → ℕ\ng (suc()) = zero\n", "()"),
        (
            "g : ℕ → ℕ\ng n = elim n [ zero() ↦ zero | suc m ↦ m ]\n",
            "()",
        ),
        ("abs : ⊥ → ℕ\nabs = λ ()\n", "()"),
        ("u : Unit {0}\nu = ()\n", "()"),
        ("t : ℕ\nt = by rfl\n", "by"),
        ("f : ℕ → ℕ\nf n = sorry\n", "sorry"),
        ("f : ℕ → ℕ\nf n = have m : ℕ := n\n  m\n", "have"),
        ("f : ℕ → ℕ\nf n = suc $ n\n", "$"),
        ("/- a comment -/\nf : ℕ\nf = zero\n", "/-"),
        ("P : Type 0\nP = ⊤\n", "⊤"),
        ("f : ℕ → ℕ\nf d = elim d with\n  | zero ↦ zero\n", "with"),
        ("P : ℕ → Type 0\nP a = a <= zero\n", "<="),
        ("t : ℕ\nt = suc 12usize\n", "5u32"),
        ("t : ℕ\nt = 'z'\n", "'a'"),
        ("t : ℕ\nt = b'é'\n", "'a'"),
        ("t : ℕ\nt = b'ab'\n", "'a'"),
        ("t : ℕ\nt = b'\\u{41}'\n", "'a'"),
        ("t : ℕ\nt = suc b\"abc\"\n", "b\"a\""),
        // (read in order, this statement is refused first for want of a `◌>>◌`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do\n  a <- zero\n  a\n",
            "<-",
        ),
        // (… and these at `a`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  a <- zero\n  a\n",
            "<-",
        ),
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  (a , b) <- zero\n  a\n",
            "<-",
        ),
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ\nt = do\n  a <- zero\n",
            "<-",
        ),
        // (`a` is bound, so the first refusal is already that of the `<-`)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\n◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n\nt : ℕ → ℕ\nt a = do\n  a <- zero\n  a\n",
            "<-",
        ),
        // (in a tactic's list)
        (
            "r : (n m : ℕ) → n ≡ m → suc m ≡ suc n\nr n m p = rw (<- p)\n",
            "<-",
        ),
        // (a nested action)
        (
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nt : ℕ\nt = do suc (<- zero)\n",
            "<-",
        ),
        ("t : (n : ℕ) (p : n ≡ n) → ℕ\nt n p = p i0\n", "i0"),
        (
            "t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m p = λ i. p (~ i)\n",
            "~",
        ),
        ("t : ℕ → ℕ\nt n = transp (λ i. ℕ) i0 n\n", "transp"),
        ("U {ℓ} : Type (lsuc ℓ)\nU = Type ℓ\n", "lsuc"),
        ("U : Type lzero\nU = ℕ\n", "lzero"),
    ] {
        let (said, way) = (said(text), way(spelling).expect(spelling));
        assert!(said.contains(way), "{text}{said}");
    }
    for (text, sign) in [
        ("p : ℕ × ℕ\np = zero , zero\n", ","),
        ("p : ℕ × ℕ\np = ⟨zero, zero⟩\n", ","),
        ("p : ℕ × ℕ\np = ⟨ zero , zero ⟩\n", ","),
        ("t : zero = zero\nt = λ _. zero\n", "="),
        ("f : ℕ = zero\n", "="),
    ] {
        let (said, way) = (said(text), way_of_a_stray(sign).expect(sign));
        assert!(said.contains(way), "{text}{said}");
    }
}

/// Each slip of form: texts that make it, which are told its hint, and a text that does as the hint says, which is admitted.
#[test]
fn a_slip_of_form_is_told_antts_way() {
    let plus = "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\na + b = a\n\n";
    let slips: &[(Slip, &[&str], &str)] = &[
        (
            Slip::Ascription,
            &[
                "t : ℕ\nt = (zero : ℕ)\n",
                "t : ℕ\nt = (? : ℕ)\n",
                "t : ℕ\nt = suc (zero : ℕ)\n",
                "t : ℕ\nt = (0 : (x : ℕ) → ℕ)\n",
