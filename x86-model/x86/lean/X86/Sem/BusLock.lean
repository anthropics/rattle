
















    (← parAll (changes.map withLock))
    match ← askPlatform (.readMsr memoryControl) with
    | none => maybe alignmentFault
    | some control => when (control.bit splitLockDisable) alignmentFault
  beforeFault m do when (← regs).virt.inGuest (maybe reportBusLock)
  else whenShownIf .misalignedBusLock (!Physical.aligned start size) note
  if crossesLine start size then note
  keepLocks (inTurn d (withLock x) (withLock y))
  keepLocks (par (withLock x) (withLock y))
  let note := modifyRegs fun r => { r with busLockDue := true }
  let r ← regs
  let z ← both
  modifyRegs fun r => { r with busLockDue := z.1.2 || z.2.2 }
  pure (r.debug.debugCtl.bld && r.cpl != ring0 && (← cpu).has .busLockDetect)
  pure (z.1.1, z.2.1)
  Sem.forM (fun x => modifyRegs fun r => { x.1 r with busLockDue := r.busLockDue || x.2 })
  when ((← quirk .splitLockControl) && !(← cpu).lacksMsr memoryControl) do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Locked accesses that stall other processors, which the kernel can trap or refuse. -/
/-- `m` locates a locked access across lines. If it faults, a host may still learn of a bus lock.
/-- A lock on more than one cache line locks the bus. SDM 3A 11.1.2, APM 2 7.3.3. -/
/-- A VMX host may learn of a bus lock at the next exit. -/
/-- As `par`, but a bus lock that either notes is kept. -/
/-- As `parLocking`, for `inTurn`. -/
/-- As `parLocking`, for `parModify`. -/
/-- The kernel can refuse locks on more than one cache line. SDM 3A 11.1.2.3. -/
/-- The result, and whether a bus lock has been noted. -/
@[expose] public section
def checkSplitLock : Sem Unit := do
def crossesLine (start size : Nat) : Bool := !Physical.within lineBytes start size
def detectsBusLocks : Sem Bool := do
def inTurnLocking {α β : Type} (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
def keepLocks {α β : Type} (both : Sem ((α × Bool) × (β × Bool))) : Sem (α × β) := do
def lockingBus {α : Type} (m : Sem α) : Sem α :=
def memoryControl : Bits 32 := 0x33#32
def noteBusLock (start size : Nat) : Sem Unit := do
def parLocking {α β : Type} (x : Sem α) (y : Sem β) : Sem (α × β) :=
def parModifyLocking (changes : List (Sem (Regs → Regs))) : Sem Unit := do
def reportBusLock : Sem Unit := notifyHost .lockedBus
def splitLockDisable : Nat := 29
def withLock {α : Type} (m : Sem α) : Sem (α × Bool) := do return (← m, (← regs).busLockDue)
end X86.Sem
module
namespace X86.Sem
public import X86.Sem.Fault
public import X86.Sem.Order
public import X86.Sem.Physical
SDM 3C 30.2.1. -/
