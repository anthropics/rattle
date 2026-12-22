









        assert!(t.steps.elaboration < 200_000, "{:?}", t.steps);
        assert_eq!(t.errors[0].kind, ElabErrorKind::ConstructorOfWrongType);
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let t = (checked.decls.iter().find(|d| d.name == "t")).expect("declared");
        let text = TEXT.replace("BINDERS", &"_ ".repeat(29));
    antt_terms::with_large_stack(|stack| {
    });
  mkP : (s : Tr) → P s
  node : Tr → Tr → Tr
  pin : (f : Tr → Tr → Tr) → Pin f
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: an `elim` of a hypothesis whose type is small in memory and doubles, written out, through a blank that is solved later. The compiler of
//! matches must come to the wrong case without writing that type out; else the declaration stops at the step limit, and its mistake is not told.
abbrev Tel : ℕ → (Tr → Tr → Tr) → Tr → Type 0
const TEXT: &str = "data ℕ : Type 0 where
data P : Tr → Type 0 where
data Pin : (Tr → Tr → Tr) → Type 0 where
data Tr : Type 0 where
fn the_wrong_constructor_is_told() {
t : (s : Tr) → ℕ
t s = via s 30 (λ BINDERS h. elim h [ zero ↦ zero ]) (pin node)
Tel (suc n) f s = P s → Tel n f (f s s)
Tel zero f s = ℕ
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, check_file_with};
via : {f : Tr → Tr → Tr} → (s : Tr) → (n : ℕ) → Tel n f s → Pin f → ℕ
via s n h p = zero
}
