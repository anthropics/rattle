-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.Output
public import X86Demo.ProofInfra.Proofs.Calls

/-! What one `write` adds to a trace. -/

@[expose] public section
namespace X86.User.Linux
variable {κ : Type} {v : View interface κ} {i : Nat} {q : Request} {a : SyscallReply}
  {fd count : U64}
  {bytes : List Byte}

theorem flatMap_note (f : Event interface → List Byte) (e : Event interface) :
    (v.note e).trace.flatMap f = v.trace.flatMap f ++ f e := by
  rw [View.note, List.flatMap_append, List.flatMap_singleton]

