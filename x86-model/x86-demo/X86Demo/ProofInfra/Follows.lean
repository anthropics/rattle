














      (isa (h.cfg.cpu j) r .instruction) ⟨r, v.mem, false⟩
      (¬ goal.mayWait → p.Ends x → Total isa h K W s fun _ => goal.post)
      Partial isa h K W s (fun _ => goal.post) ∧
    (i : Nat) (x : σ) (u : UserRegs) (v : View I κ),
    (K : Kernel I κ) (W : World I ω) (goal : TraceSpec I) (p : Spec I κ σ) (s : Closed I κ ω)
    Always isa h K W s (fun _ => goal.allowed) ∧
    goal.allowed v.trace → W.Reachable s.trace s.world →
    KernelProgWp f K W goal i (p.After x false) (K.enter i (syscallContext saved r) .syscall) [] v
    KernelProgWp f K W goal i (p.After x true) (K.enter i u .interrupt) [] v
    NothingPending r.hidden →
    p.Committed f K W goal i x { v with mem := y.mem } y.saved r r.inUserMode
    Refines isa h f K W goal i p → Alone f s i v → s.threads.get i = .ready u → p.Inv x u v →
    Wp h (K.space v.kernel) f (p.Done f K W goal i x v) (p.Raised f K W goal i x v)
    { v with mem := y.mem }
  (goal : TraceSpec I) (i : Nat) (p : Spec I κ σ)
  (∃ y, p.Next x y ∧ p.Inv y u v) ∨ (delayed ∧ p.Inv x u v)
  /-- What holds between instructions. -/
  answers : ∀ x, ∃ a, I.allows x a
  buffered : ∀ e, e ∈ m.buffer.get i → f.Writes e.bytes.loc
  calm : ∀ x u v, p.Inv x u v → K.signalPending v.kernel i = false
  CommitsInModel y.saved r r.inUserMode ∧
  copies : ∀ a x, x ∈ m.prefetched.get a → ∀ y, y ∈ x.bytes → f.code y.1 → y.2 = seen.get y.1
  current : ∀ x u v, p.Inv x u v → v.Current K i
  drained : ∀ a, a ≠ i → m.drained a
  instruction : ∀ x r v j, p.Inv x r.user v → ThreadMode h (K.hasTiles v.kernel i) r.system →
  interrupt : ∀ x u v, p.Inv x u v →
  Inv : σ → UserRegs → View I κ → Prop
  kernel : s.kernel = v.kernel
  KernelProgWp f K W goal i (p.After x y.delayed) (K.enter i y.saved.user (.fault e)) []
  mem : Sees f s.mem (.processor i) v.mem
  Next : σ → σ → Prop
  others : ∀ j, j ≠ i → s.threads.get j = .absent
  quiet : W.Passive
  running : s.status = none
  same : f.Same seen (m.view i)
  trace : s.trace = v.trace
  valid : f.Valid
  | false =>
  | step {x : σ} (next : ∀ y, p.Next x y → p.Ends y) : p.Ends x
  | true => p.After x false r.user v
  ∀ (I : Interface) (κ σ ω : Type) (isa : Isa) (h : UserConfig) (f : Footprint)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! From single instructions to whole runs, for a process with one thread. -/
/-- A lone thread that follows a `Spec` meets the goal. -/
/-- An abstract program, with one step for each instruction. -/
/-- Only agent `i` has buffered stores, and it sees `seen`. -/
/-- The `Spec` has taken one step from `x` or, if `delayed`, perhaps none. -/
/-- There is no infinite sequence of steps. -/
/-- Thread `i` is the only one, and `v` is its view. -/
@[expose] public section
def Adequate : Prop :=
def Spec.After (p : Spec I κ σ) (x : σ) (delayed : Bool) (u : UserRegs) (v : View I κ) : Prop :=
def Spec.Committed (x : σ) (v : View I κ) (saved r : Regs) : (user : Bool) → Prop
def Spec.Done (x : σ) (v : View I κ) (r : Regs) (y : InstrState) : Prop :=
def Spec.Raised (x : σ) (v : View I κ) (e : Exception) (y : InstrState) : Prop :=
end X86.User
inductive Spec.Ends (p : Spec I κ σ) : σ → Prop
module
namespace X86.User
public import X86Demo.ProofInfra.Wp
structure Alone (s : Closed I κ ω) (i : Nat) (v : View I κ) : Prop where
structure Refines : Prop where
structure Sees (m : Memory Nat) (i : Agent Nat) (seen : Contents) : Prop where
structure Spec (I : Interface) (κ σ : Type) where
variable (isa : Isa) (h : UserConfig) (f : Footprint) (K : Kernel I κ) (W : World I ω)
variable {I : Interface} {κ σ ω : Type}
