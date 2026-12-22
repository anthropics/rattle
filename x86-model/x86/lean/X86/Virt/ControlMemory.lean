

















    (← regs).virt.leases
    ask (.store .plain (loc.place (← anyBits (8 * loc.length))))
    let loc ← anyPart x
  implicitRmw (← physical a (n / 8)) f
  let byte ← loadPhysical 8 (map.toNat + i / 8)
  let loc ← anyPart x
  let onApic := (← regs).paging.onApicAccessPage a
  let seen := loc.place (← ask (.load loc))
  let skipped ← anyUpTo (x.size - 1)
  lift (Physical.loadPiece n ⟨0, ← physical a (n / 8)⟩)
  lift (Physical.storePiece .plain v ⟨0, ← physical a (n / 8)⟩)
  maySkip checkLeases
  misusedIf (onApic || pageBytes <ᵇ a % pageBytes + bytes || !(← ask (.virt (.isRam a))))
  persistVirt fun v => { v with leases := f v.leases }
  physical (x.start + skipped) (← anyUpTo (x.size - skipped))
  pure ((← parAll (bits.map (mapBit map))).any id)
  pure (byte.bit (i % 8))
  pure (List.range' a bytes)
  renew { start := start, size := size, occupied := false, seen := [] }
  renew { start := start, size := size, occupied := true, seen := [] }
  Sem.forM (fun x => do misusedIf (x.seen.loc.place (← ask (.load x.seen.loc)) != x.seen))
  setLeases (·.filter fun x => !pages.contains (x.start - x.start % pageBytes))
  setLeases fun xs => { x with seen := seen } :: xs.filter (·.start != x.start)
  when x.occupied do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Access by physical address, and the memory that a processor leases for its guests. -/
/-- Atomic, and need not wait for older stores. Returns the old value. -/
/-- Bytes within one page of ordinary memory. -/
/-- The leases may go unchecked, since loading them would hold back later loads. -/
/-- What follows a store to leased memory is undefined. SDM 3C 27.11, APM 2 15.5.1. -/
/-- Write any bytes to occupied memory, then remember any part of the lease. A store to any byte
@[expose] public section
def anyMapBit (map : Bits 64) (bits : List Nat) : Sem Bool := do
def anyPart (x : Lease) : Sem Loc := do
def checkLeases : Sem Unit := do
def lease (start : PAddr) (size : Nat) : Sem Unit :=
def loadPhysical (n : Nat) (a : PAddr) : Sem (Bits n) := do
def mapBit (map : Bits 64) (i : Nat) : Sem Bool := do
def misusedIf (b : Bool) : Sem Unit := when b (stuck .controlBlock)
def occupy (start : PAddr) (size : Nat) : Sem Unit :=
def physical (a : PAddr) (bytes : Nat) : Sem Loc := do
def release (pages : List PAddr) : Sem Unit :=
def renew (x : Lease) : Sem Unit := do
def setLeases (f : List Lease → List Lease) : Sem Unit :=
def storePhysical (a : PAddr) (v : Bits n) : Sem Unit := do
def updatePhysical (a : PAddr) (f : Bits n → Bits n) : Sem (Bits n) := do
end X86.Virt
is then noticed in some run. -/
module
namespace X86.Virt
open Sem
public import X86.Machine.Guest.NestedWalk
public import X86.Virt.Common
variable {n : Nat}
