













  a.field 0 zeros == 0 && a >>> c.physBits == 0#64
  Bits.ofFlags 64 (bits.map fun x => (x.1, c.has x.2))
  gpIf (v &&& unused != 0#64 && (← quirk .msrBitsReserved))
  if bits == 0#64 then pure v else do pure (v ^^^ (← anyWithin bits))
  pure (v &&& ~~~unused)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Masks for system registers. -/
/-- `v` with any of `bits` flipped. -/
/-- A physical address whose low `zeros` bits are clear. -/
/-- Clear the `unused` bits of a value written to an MSR; Intel faults if any is set. -/
/-- The bits whose feature is present. -/
@[expose] public section
def anyWithin (bits : Bits 64) : Sem (Bits 64) := do return (← anyBits 64) &&& bits
def bitsAt (positions : List Nat) : Bits 64 := Bits.ofFlags 64 (positions.map fun i => (i, true))
def bitsBelow (n : Nat) : Bits 64 := ~~~(everyBit <<< n)
def CpuModel.aligned (c : CpuModel) (zeros : Nat) (a : Bits 64) : Bool :=
def CpuModel.bitsFor (c : CpuModel) (bits : List (Nat × Feature)) : Bits 64 :=
def disturb (bits v : Bits 64) : Sem (Bits 64) :=
def dropUnused (v unused : Bits 64) : Sem (Bits 64) := do
def everyBit : Bits 64 := Bits.allOnes 64
def high32 : Bits 64 := everyBit <<< 32
end Insn
end X86
module
namespace Insn
namespace X86
open Sem
public import X86.Sem.Fault
