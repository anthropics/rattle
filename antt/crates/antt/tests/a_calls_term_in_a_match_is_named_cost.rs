// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The question whether a clause holds costs little where its right side holds a large term of a tactic's call.

use antt_elab::session::{DeclReport, Status, check_file};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : Type 0 where
  ok : P

both : P → P → P
both a b = a

under : (P → P) → P
under f = f ok

abbrev same : (i : 𝕀) → Type 0 [ i = 0 ↦ P | i = 1 ↦ P ]
same i = P

";

/// Each text declares `t`. `CALL x` is a call whose term applies a chain of lemmas to `x`.
const TEXTS: [&str; 14] = [
    "t : ℕ → P → P\nt zero p = CALL p\nt (suc n) p = p\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (t n p)\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = t n p in CALL h\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = both p (t n p) in CALL h\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (both (t n p) (t n ok))\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = let h = both p p in CALL h\n",
    "t : ℕ → P → P\nt = elim [ zero ↦ λ p. p | suc (n → h) ↦ λ p. CALL (h p) ]\n",
    "t : ℕ → P → P\nt n p = elim n [ suc zero ↦ CALL p | _ ↦ p ]\n",
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = t n (CALL p)\n",
    // (in a check that waits for its type, and in a term that does)
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = (λ (A : Type 0) (x : A) (e : A → P). e x) _ (CALL p) (λ (x : P). x)\n",
    "data Q : P → Type 0 where\n  q : (p : P) → Q p\n\nabbrev F : ℕ → Type 0\nF zero = P\nF (suc _) = ℕ\n\nat : {n : ℕ} → F n → Id ℕ n zero → P\nat x e = ok\n\nt : ℕ → P → P\nt zero p = p\nt (suc n) p = at (both p (CALL p)) refl\n",
    // (a call with no task of its own)
    "t : ℕ → P → P\nt zero p = p\nt (suc n) p = CALL (elim n [ zero ↦ p | suc _ ↦ ok ])\n",
    "t : ℕ → P → P\nt n p = go n\n  where\n    go : ℕ → P\n    go zero = CALL p\n    go (suc m) = p\n",
    "mutual\n  t : ℕ → P → P\n  t zero p = p\n  t (suc n) p = CALL (u n p)\n\n  u : ℕ → P → P\n  u zero p = p\n  u (suc n) p = t n p\n",
];

/// Reads `of` from the report on `t`, with so many lemmas, each of which uses the one before twice.
fn read<T: Send + 'static>(text: &str, lemmas: usize, of: fn(&DeclReport) -> T) -> T {
    let lemma = |k: usize| {
        let before = k - 1;
        format!("let g{k} : P → P = λ x. under (λ y. both (g{before} x) (g{before} y)) in ")
    };
    let chain: String = (1..=lemmas).map(lemma).collect();
    let (before, after) = text.split_once("CALL ").unwrap_or((text, ""));
    let argument = match after.starts_with('(') {
        true => {
            let mut open = 0;
            let mut closes = |c| {
                open += i32::from(c == '(') - i32::from(c == ')');
                open == 0
            };
            after.find(&mut closes).expect("it is closed") + 1
        }
        false => 1,
    };
    let (x, after) = after.split_at(argument);
    let text = format!(
        "{HEAD}{before}rw same ((let g0 : P → P = λ x. both x x in {chain}g{lemmas}) {x}){after}"
    );
