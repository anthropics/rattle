-- Copyright (c) 2016 Jeremy Avigad. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
-- Modified by Anthropic, 2026-12-13
import Init
/-! `TrOv.X` replaces `X`. Lean's proof decides a conjunction by computing through `&&` at a stuck test, where std's `&&` doesn't convert with Lean's body. The proof is that of Init/Data/Int/DivMod/Lemmas.lean, changed. -/
set_option autoImplicit false
open Int

theorem TrOv.Int.sign_ediv (a b : Int) : sign (a / b) = if 0 ≤ a ∧ a < b.natAbs then 0 else sign a * sign b := by
  induction b using wlog_sign
  case inv => simp; split <;> simp [Int.mul_neg]
  case w b =>
    match b with
    | 0 => simp
    | b + 1 =>
