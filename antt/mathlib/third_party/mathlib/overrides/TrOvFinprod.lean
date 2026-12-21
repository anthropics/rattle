-- Copyright (c) 2020 Kexing Ying and Kevin Buzzard. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Kexing Ying, Kevin Buzzard, Yury Kudryashov
-- Modified by Anthropic, 2026-12-13
import Mathlib.Algebra.BigOperators.Finprod
/-! A sum over the proofs of a proposition, by cases: Lean's proofs go through `PLift` at that proposition. -/
open scoped Classical

