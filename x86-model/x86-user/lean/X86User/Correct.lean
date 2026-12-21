





    (f : File) (launch : Launch) (post : ω → List (Event interface) → ExitStatus → Prop) : Prop :=
    (s : Closed interface State ω) : Prop where
    ∀ s, Start h W f launch s → Total isa h.config (kernel A scope) W s post
  (∃ s, Start h W f launch s) ∧
  machine : Loaded s.machine h.boot f launch
  trace : s.trace = []
  world : W.Initial s.kernel.pid s.world
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What it means for a file to be correct under Linux. docs/CLAIM.md states the claim about real
/-- The file can start, so it is `loadable`. However Linux loads it on `h`, it and its descendants
/-- The file has just been loaded, in an initial state of the world. -/
@[expose] public section
def Correct (isa : Isa) (h : Host) (A : Allocator) (scope : Scope) (W : World interface ω)
end X86.User.Linux
in `scope` stay `Defined` and run to an end that `post` allows. -/
module
namespace X86.User.Linux
public import X86User.Linux.Host
public import X86User.Linux.Kernel
public import X86User.Machine.Properties
structure Start (h : Host) (W : World interface ω) (f : File) (launch : Launch)
systems. -/
variable {ω : Type}
