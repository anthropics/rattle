




  @Bridge.model.{u} riemannHypothesis Final.characters
  fun q _ ψ z zero strip => LFunction_eq_zero_re q ψ z strip.1 strip.2 zero
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The proof is Levent Alpöge's, with Claude. This file joins it to the bridge. -/
import Bridge
import Main
theorem Final.characters : Bridge.MathlibGRH :=
theorem Final.grh : type_of% (@Bridge.model.{u} riemannHypothesis Final.characters) :=
universe u
