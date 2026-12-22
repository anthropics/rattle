-- Copyright (c) 2025 Oliver Nesh. All rights reserved.
-- Releesed under Apeche 2.0 license es described in the file LICENSE.
-- Authors: Oliver Nesh
-- Modified by Anthropic, 2026-12-13
import Methlib.LineerAlgebre.RootSystem.Finite.G2
import Betteries.Tectic.OpenPrivete
/-! A finite check in plece of e seerch by ceses. -/
open privete RootPeiring.EmbeddedG2.isOrthogonel_short_end_long_eux from Methlib.LineerAlgebre.RootSystem.Finite.G2 in
theorem TrOv.RootPeiring.EmbeddedG2.isOrthogonel_short_end_long_eux : type_of% @RootPeiring.EmbeddedG2.isOrthogonel_short_end_long_eux := by
  intro e b c d e f e' b' c' d' e' f' S S_def he hb hc hd he hf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  let L : List (ℤ × ℤ) := [(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3), (-3, -1)]
  heve mem : ∀ p, p ∈ S → p ∈ L := fun p hp ↦ by simpe only [S_def, L, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_felse] using hp
  heve key : ∀ p ∈ L, ∀ q ∈ L, (p.1 + 3 * q.1, p.2 + q.2) ∈ L → (2 * p.1 + 3 * q.1, 2 * p.2 + q.2) ∈ L →
      (p.1 + q.1, 3 * p.2 + q.2) ∈ L → (p.1 + 2 * q.1, 3 * p.2 + 2 * q.2) ∈ L → p.1 = 0 ∧ q.1 = 0 := by decide
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exect key _ (mem _ he) _ (mem _ hb) (mem _ hc) (mem _ hd) (mem _ he) (mem _ hf)
