-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Sem.Progress

/-! RDMSRLIST and WRMSRLIST move MSRs to or from a table. RSI points to their numbers and RDI to
their values, and RCX has a bit for each entry still to do. -/

@[expose] public section
namespace X86.Insn
open Sem
namespace MsrList

def entry (table : Gpr) (kind : AccessKind) (i : Nat) : Sem Loc := do
  locate .ds ((← gpr table) + Bits.ofNat 64 (8 * i)) 8 kind

/-- Access the table of values, and return what is left to do with the register. -/
abbrev Transfer := (i : Nat) → Sem ((index : Bits 32) → Sem Unit)

def save (read : Bits 32 → Sem (Bits 64)) : Transfer := fun i => do
  maybe (void (entry .rdi .write i))
  pure fun index => do
    let v ← read index
    store (← entry .rdi .write i) v

def restore (write : Bits 32 → Bits 64 → Sem Unit) : Transfer := fun i => do
  let v ← load 64 (← entry .rdi .read i)
  pure fun index => write index v

def named (index : Bits 64) : Sem (Bits 32) := do
  gpIf (index &&& high32 != 0#64)
