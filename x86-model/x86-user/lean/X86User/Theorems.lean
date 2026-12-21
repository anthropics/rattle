-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.EqUpToRest
public import X86User.Exec.Interp
public import X86User.Correct

/-! The top-level statements. Proofs are in `Proofs`. -/

@[expose] public section
namespace X86.User.Theorems
open Linux

/-- Each level of evidence has an exact host, with AVX2, many processors and any valid settings,
such as the usual ones. -/
def ValidHostExists : Prop :=
  ∀ (last : Nat) (e : Evidence), last < 2 ^ 32 →
    (Settings.usual last).valid ∧ ∀ c : Settings, c.valid →
    ∃ h : Host, h.lastCore = last ∧ h.settings = c ∧ h.Valid e ∧ h.cfg.Exact e ∧
      (h.osxsave && h.xcr0.avx) ∧ h.Supports [.avx, .avx2, .fma, .f16c, .bmi1, .bmi2]

/-- Every state a `Defined` process reaches is on a fair run, so `Total` speaks of it. -/
def FairRunExists : Prop :=
  ∀ (I : Interface) (κ ω : Type) (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s t : Closed I κ ω),
    Defined isa h K W s → Reachable isa h K W s t →
    ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = t
