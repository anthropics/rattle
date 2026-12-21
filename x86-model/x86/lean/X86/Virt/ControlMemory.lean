-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.NestedWalk
public import X86.Virt.Common

/-! Access by physical address, and the memory that a processor leases for its guests. -/

@[expose] public section
namespace X86.Virt
open Sem
variable {n : Nat}

def misusedIf (b : Bool) : Sem Unit := when b (stuck .controlBlock)

/-- Bytes within one page of ordinary memory. -/
def physical (a : PAddr) (bytes : Nat) : Sem Loc := do
  let onApic := (← regs).paging.onApicAccessPage a
  misusedIf (onApic || pageBytes <ᵇ a % pageBytes + bytes || !(← ask (.virt (.isRam a))))
  pure (List.range' a bytes)

def loadPhysical (n : Nat) (a : PAddr) : Sem (Bits n) := do
  lift (Physical.loadPiece n ⟨0, ← physical a (n / 8)⟩)

def storePhysical (a : PAddr) (v : Bits n) : Sem Unit := do
  lift (Physical.storePiece .plain v ⟨0, ← physical a (n / 8)⟩)

/-- Atomic, and need not wait for older stores. Returns the old value. -/
def updatePhysical (a : PAddr) (f : Bits n → Bits n) : Sem (Bits n) := do
  implicitRmw (← physical a (n / 8)) f

def anyPart (x : Lease) : Sem Loc := do
  let skipped ← anyUpTo (x.size - 1)
  physical (x.start + skipped) (← anyUpTo (x.size - skipped))

def setLeases (f : List Lease → List Lease) : Sem Unit :=
