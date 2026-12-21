











    commitProgress
    finish (← named index)
    let next ← prepare t i
    let v ← read index
    let waiting ← anyUpTo ready.length
    maybe setResumeFlag
    restart
    runAhead t (ready.drop (ready.length - waiting) ++ [next]) rest
    Sem.forM id (ready.take (ready.length - waiting))
    setGpr .rcx ((← gpr .rcx).setBit i false)
    store (← entry .rdi .write i) v
  gpIf (((← gpr .rsi) ||| (← gpr .rdi)).slice 0 3 != 0#3)
  gpIf (index &&& high32 != 0#64)
  let finish ← t i
  let index ← load 64 (← entry .rsi .read i)
  let left ← anyUpTo (todo.length - 1)
  let todo := (List.range 64).filter (← gpr .rcx).bit
  let v ← load 64 (← entry .rdi .read i)
  locate .ds ((← gpr table) + Bits.ofNat 64 (8 * i)) 8 kind
  maybe (void (entry .rdi .write i))
  maybe (void (named index))
  pure (Bits.zext 32 index)
  pure do
  pure fun index => do
  pure fun index => write index v
  runAhead t [] (todo.take (todo.length - left))
  when (left != 0 || (!todo.isEmpty && (← anyBool))) do
  | [] => Sem.forM id ready
  | i :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! RDMSRLIST and WRMSRLIST move MSRs to or from a table. RSI points to their numbers and RDI to
/-- Access the table of values, and return what is left to do with the register. -/
/-- An interrupt or trap may come after any entry. -/
/-- The tables may be read ahead of the registers. -/
@[expose] public section
abbrev Transfer := (i : Nat) → Sem ((index : Bits 32) → Sem Unit)
def entry (table : Gpr) (kind : AccessKind) (i : Nat) : Sem Loc := do
def named (index : Bits 64) : Sem (Bits 32) := do
def prepare (t : Transfer) (i : Nat) : Sem (Sem Unit) := do
def restore (write : Bits 32 → Bits 64 → Sem Unit) : Transfer := fun i => do
def run (t : Transfer) : Sem Unit := do
def runAhead (t : Transfer) (ready : List (Sem Unit)) : List Nat → Sem Unit
def save (read : Bits 32 → Sem (Bits 64)) : Transfer := fun i => do
end MsrList
end X86.Insn
module
namespace MsrList
namespace X86.Insn
open Sem
public import X86.Msr.Msr
public import X86.Sem.Progress
their values, and RCX has a bit for each entry still to do. -/
