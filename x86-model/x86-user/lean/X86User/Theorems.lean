









      (h.osxsave && h.xcr0.avx) ∧ h.Supports [.avx, .avx2, .fma, .f16c, .bmi1, .bmi2]
      Closed.Simulates (isaWithin small) h K W s (isaWithin large) Closed.EqUpToRest
    (isa : Isa) (h : UserConfig) (K : Kernel I κ) (s t : UserMachine I κ) (l : StepLabel I),
    (K : Kernel I κ) (W : World I ω) (s : Closed I κ ω),
    (Settings.usual last).valid ∧ ∀ c : Settings, c.valid →
    (W : World I ω) (s t : Closed I κ ω),
    (∀ regs bytes i, small regs bytes i → large regs bytes i) →
    Defined (isaWithin large) h K W s ∧
    Defined (isaWithin small) h K W s →
    Defined isa h K W s → Reachable isa h K W s t →
    h.settings.valid → loadable f launch → isTaskId id → W.Initial id w →
    Step isa h K s l t ↔ ∃ a, a.Valid h K s ∧ Interp.next isa h K s a = some (l, t)
    ∃ h : Host, h.lastCore = last ∧ h.settings = c ∧ h.Valid e ∧ h.cfg.Exact e ∧
    ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = t
    ∃ s : Closed interface State ω, Start h W f launch s ∧ s.world = w
  ∀ (I : Interface) (κ ω : Type) (isa : Isa) (h : UserConfig) (K : Kernel I κ)
  ∀ (I : Interface) (κ ω : Type) (small large : InstrSet) (h : UserConfig)
  ∀ (I : Interface) [DecidableEq I.Request] [DecidableEq I.Choice] (κ : Type)
  ∀ (last : Nat) (e : Evidence), last < 2 ^ 32 →
  ∀ (ω : Type) (h : Host) (W : World interface ω) (f : File) (launch : Launch) (id : U64) (w : ω),
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The top-level statements. Proofs are in `Proofs`. -/
/-- A process `Defined` within a subset is so with more instructions, and has no new runs. -/
/-- Each choice of Linux has an allowed answer. -/
/-- Each level of evidence has an exact host, with AVX2, many processors and any valid settings,
/-- Every state a `Defined` process reaches is on a fair run, so `Total` speaks of it. -/
/-- The interpreter takes exactly the steps of the machine. The proof in antt, which is
/-- With valid settings, a `loadable` file can start under any valid number for which the world
@[expose] public section
constructive, needs decidable equality. -/
def AnswerExists : Prop := ∀ c, ∃ a, interface.allows c a
def FairRunExists : Prop :=
def StartExists : Prop :=
def SubsetSuffices : Prop :=
def UserInterpreterExact : Prop :=
def ValidHostExists : Prop :=
end X86.User.Theorems
has an initial state. -/
module
namespace X86.User.Theorems
open Linux
public import X86User.Correct
public import X86User.EqUpToRest
public import X86User.Exec.Interp
such as the usual ones. -/
