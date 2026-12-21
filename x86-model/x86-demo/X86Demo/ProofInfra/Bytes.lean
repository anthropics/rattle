-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! Memory by linear address. -/

@[expose] public section
namespace X86.User

def Footprint.allows (f : Footprint) (kind : AccessKind) (a : PAddr) : Prop :=
  match kind with
  | .read => f.stable a
  | .write => f.stable a ∧ f.writable a
  | .execute => f.code a
  | .shadowRead | .shadowWrite => False

/-- The bytes from `la` on are these, and the thread may use them for `kind`. -/
