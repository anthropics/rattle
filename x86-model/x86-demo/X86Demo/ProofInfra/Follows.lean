-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! From single instructions to whole runs, for a process with one thread. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ σ ω : Type}

/-- An abstract program, with one step for each instruction. -/
structure Spec (I : Interface) (κ σ : Type) where
  /-- What holds between instructions. -/
  Inv : σ → UserRegs → View I κ → Prop
  Next : σ → σ → Prop

/-- The `Spec` has taken one step from `x` or, if `delayed`, perhaps none. -/
def Spec.After (p : Spec I κ σ) (x : σ) (delayed : Bool) (u : UserRegs) (v : View I κ) : Prop :=
  (∃ y, p.Next x y ∧ p.Inv y u v) ∨ (delayed ∧ p.Inv x u v)

/-- There is no infinite sequence of steps. -/
inductive Spec.Ends (p : Spec I κ σ) : σ → Prop
  | step {x : σ} (next : ∀ y, p.Next x y → p.Ends y) : p.Ends x

variable (isa : Isa) (h : UserConfig) (f : Footprint) (K : Kernel I κ) (W : World I ω)
  (goal : TraceSpec I) (i : Nat) (p : Spec I κ σ)

def Spec.Committed (x : σ) (v : View I κ) (saved r : Regs) : (user : Bool) → Prop
  | true => p.After x false r.user v
  | false =>
    KernelProgWp f K W goal i (p.After x false) (K.enter i (syscallContext saved r) .syscall) [] v

def Spec.Done (x : σ) (v : View I κ) (r : Regs) (y : InstrState) : Prop :=
  CommitsInModel y.saved r r.inUserMode ∧
    p.Committed f K W goal i x { v with mem := y.mem } y.saved r r.inUserMode

def Spec.Raised (x : σ) (v : View I κ) (e : Exception) (y : InstrState) : Prop :=
  KernelProgWp f K W goal i (p.After x y.delayed) (K.enter i y.saved.user (.fault e)) []
    { v with mem := y.mem }
