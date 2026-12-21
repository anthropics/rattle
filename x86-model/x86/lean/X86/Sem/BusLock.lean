-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Order
public import X86.Sem.Physical

/-! Locked accesses that stall other processors, which the kernel can trap or refuse. -/

@[expose] public section
namespace X86.Sem

def crossesLine (start size : Nat) : Bool := !Physical.within lineBytes start size

def detectsBusLocks : Sem Bool := do
  let r ← regs
  pure (r.debug.debugCtl.bld && r.cpl != ring0 && (← cpu).has .busLockDetect)

/-- A lock on more than one cache line locks the bus. SDM 3A 11.1.2, APM 2 7.3.3. -/
def noteBusLock (start size : Nat) : Sem Unit := do
  let note := modifyRegs fun r => { r with busLockDue := true }
  if crossesLine start size then note
  else whenShownIf .misalignedBusLock (!Physical.aligned start size) note

/-- A VMX host may learn of a bus lock at the next exit. -/
def reportBusLock : Sem Unit := notifyHost .lockedBus

/-- `m` locates a locked access across lines. If it faults, a host may still learn of a bus lock.
SDM 3C 30.2.1. -/
def lockingBus {α : Type} (m : Sem α) : Sem α :=
  beforeFault m do when (← regs).virt.inGuest (maybe reportBusLock)

