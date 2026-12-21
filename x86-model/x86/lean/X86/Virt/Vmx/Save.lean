-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.Space
public import X86.Virt.Vmx.Swap
public import X86.Virt.Vmx.Timer

/-! The VMCS fields set on leaving a guest: why it left, and its state. SDM 3C 30.1 to 30.3. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs PendingDebug

def VmxExit.byVector (x : VmxExit) (vector : Bits 8) : Bool :=
  x.code == exception && x.event.any (EventWord.vector · == vector)

/-- The bits of the qualification that have a meaning. APX widens the number of a register.
SDM 3C Tables 30-1 to 30-7. -/
def VmxExit.definedBits (x : VmxExit) (c : CpuModel) : Bits 64 :=
  let wide := c.bitsFor [(12, .apx)]
  if x.byVector VectorOf.debug then 0x1680F#64 else
  ([(taskSwitch, 0xC000FFFF#64), (controlReg, 0xFFFF0F7F#64 ||| wide),
    (debugReg, 0xF17#64 ||| wide), (io, 0xFFFF007F#64), (apicAccess, bitsBelow 17),
    (eptViolation, bitsBelow 17)].lookup x.code).getD everyBit

def VmxExit.savedQualification (x : VmxExit) : Sem (Bits 64) := do
  let spare := ~~~x.definedBits (← cpu)
  let free ← showsIf .vmxReportsFree (spare != 0#64)
  disturb (if free then spare else 0#64) (x.qualification.getD 0#64)

namespace VmxGuest
variable (g : VmxGuest)

def anyFields (fields : List Nat) : Sem VmcsFields :=
  Sem.mapM (fun f => do pure (f, ← anyWithin (bitsBelow (width f)))) fields

/-- A field that the exit does not use. -/
def idleField (field bits : Nat) (usual : Sem (Bits 64)) : Sem (Nat × Bits 64) := do
  return (field, ← if ← shows .idleExitFieldsFree then anyWithin (bitsBelow bits) else usual)

/-- An unused error code is free under a hypervisor. -/
def idleCode : Sem (Bits 64) := do
  if (← cpu).has .hypervisor then anyWithin (bitsBelow 32) else pure 0#64

def eventFields (field : Nat) : Option (Bits 64) → Sem VmcsFields
  | some e => pure [(field, e &&& ~~~high32), (field + 2, e >>> 32)]
  | none => Sem.mapM id [idleField field 31 (pure 0#64), idleField (field + 2) 32 idleCode]

/-- The event whose delivery is cut short. SDM 3C 30.2.4 and FRED 11.6.3 differ on the mark of an
injected double fault. -/
def originalWord (e : Interrupt) : Sem EventWord := do
  let r ← regs
  let inner := (← startRegs).delivering.isSome || r.virt.injected.any (·.nestedException)
  let nested := r.cr4.fred && e.kind == .hardwareException && inner
  let marks ← if nested && e.isDoubleFault then anyOf false [r.virt.injected.isSome]
    else pure nested
  pure ((← eventWord e.kind e).marked (← usualBit false) marks)

def originalExtra (e : Interrupt) : Sem (Bits 64) := do
  let r ← regs
  if !r.cr4.fred || r.notifiedBy e then anyBits 64
  else pure ((r.virt.injected.map (·.data)).getD (← Fred.eventData e))

def originalFields : Option Interrupt → Sem VmcsFields
  | some e => do
    let word ← originalWord e
    pure ((originalData, ← originalExtra e) :: (← eventFields originalEvent (some word)))
  | none => do pure ((← anyFields [originalData]) ++ (← eventFields originalEvent none))

def reportedAddress (la : Bits 64) : Sem (Bits 64) := do
  let low := (← regs).addressWidth.wrap la
  return if ← showsIf .exitAddressNarrow (low != la) then low else la

def lockedBus (during : ExitContext) : Bool :=
  g.vmcs.has .busLockExiting && (during.lockedBus || g.lockExit)

def reasonWord (code : Nat) (lockedBus : Bool) : Bits 64 :=
  (Bits.ofNat 64 code).setBit ExitReason.busLock lockedBus

def lengthTo (next : Bits 64) : Sem (Bits 64) := do return (next - (← regs).rip) &&& 15#64

/-- After most faults the instruction reports its length. -/
def usualLength (during : ExitContext) : Sem (Bits 64) :=
  match during.next.filter fun _ => during.event.isNone with
  | some next => lengthTo next
  | none => anyWithin 15#64

/-- The length of the instruction that exits, or that asked for the event being delivered. -/
def lengthField (x : VmxExit) (during : ExitContext) : Sem (Nat × Bits 64) := do
  let asked := (during.event.filter (·.1.byInstruction)).map (·.2)
  let unlisted := [VmxExit.eptMisconfigured, VmxExit.instructionTimeout].contains x.code
  let promised := if unlisted then none else asked
  match x.nextRip.or promised with
  | some next => do return (instructionLength, ← lengthTo next)
  | none => idleField instructionLength 32 ((asked.map lengthTo).getD (usualLength during))

def report (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
  let locked ← if x.code == VmxExit.busLock then usualBit true else pure (g.lockedBus during)
  let free ← anyFields [msrData, extendedInfo, ioRcx, ioRsi, ioRdi, ioRip]
  let idle ← Sem.mapM id
    [idleField instructionInfo 32 (pure 0#64),
     idleField guestPhysical 64 (pure (g.vmcs.get guestPhysical)),
     idleField guestSmbase 32 (anyOf 0#64 [g.vmcs.get guestSmbase])]
  let linear ← (x.linear.map reportedAddress).getD (anyBits 64)
  pure (free ++ idle ++ (← originalFields (during.event.map (·.1))) ++
    (← eventFields exitingEvent x.event) ++
    [← lengthField x during, (guestLinear, linear), (exitReason, reasonWord x.code locked),
