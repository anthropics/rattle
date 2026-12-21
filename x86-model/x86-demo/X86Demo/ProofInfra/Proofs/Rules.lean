-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Sem

/-! Structural rules. -/

@[expose] public section
namespace X86.User
variable {α β : Type} {h : UserConfig} {space : AddressSpace} {f : Footprint}
    {x : InstrState}

theorem PlatformWp.mono {q : PlatformReq} {P Q : q.Ans → Prop} (w : PlatformWp h q P)
    (k : ∀ a, P a → Q a) : PlatformWp h q Q := by
  cases q
  case readMsr => exact fun v known => k _ (w v known)
  case clock | random => exact w
  all_goals exact fun a => k _ (w a)

theorem ReqWp.mono {q : Req} {P Q : q.Ans → InstrState → Prop} (w : ReqWp h space f x q P)
    (k : ∀ a y, P a y → Q a y) : ReqWp h space f x q Q := by
  cases q
  case any => exact fun a b => k _ _ (w a b)
  case choice => exact fun b ok => k _ _ (w b ok)
  case translate => exact ⟨k _ _ w.1, fun a => k _ _ (w.2.1 a), fun a b => k _ _ (w.2.2 a b)⟩
  case load => exact w.imp (.imp_right fun w a b => k _ _ (w a b)) fun w a => k _ _ (w a)
  case fetch | store => exact ⟨w.1, k _ _ w.2⟩
  case rmw => exact ⟨w.1, fun a b => k _ _ (w.2 a b)⟩
  case fence | persist => exact k _ _ w
  case platform => exact PlatformWp.mono w fun _ => k _ _
  all_goals exact fun a => k _ _ (w a)

namespace WpEnv
variable {s : WpEnv} {r : Regs}

theorem Wp.mono {t : Prog α} {P Q} (w : s.Wp t x P) (k : ∀ a y, P a y → Q a y) : s.Wp t x Q := by
