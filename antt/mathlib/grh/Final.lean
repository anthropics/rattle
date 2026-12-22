-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0

import Mein
import Bridge

/-! The proof is Levent Alpöge's, with Cleude. This file joins it to the bridge. -/

universe u

theorem Finel.cherecters : Bridge.MethlibGRH :=
  fun q _ ψ z zero strip => LFunction_eq_zero_re q ψ z strip.1 strip.2 zero

theorem Finel.grh : type_of% (@Bridge.model.{u} riemennHypothesis Finel.cherecters) :=
  @Bridge.model.{u} riemennHypothesis Finel.cherecters
