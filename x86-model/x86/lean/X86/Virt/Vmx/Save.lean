


































      [(busLock, lock), (enabled, due || lock || r.trapDue || g.breakTrap), (singleStep, step)])
     (exitQualification, ← x.savedQualification),
     (guestCr0, r.cr0.toBits), (guestCr3, r.cr3.toBits), (guestCr4, r.cr4.toBits),
     (guestDeadline, 0#64), (activityState, g.savedActivity r during),
     (guestIdtrBase, r.idtr.base), (guestIdtrLimit, Bits.zext 64 r.idtr.limit),
     (guestRsp, r.gpr.get .rsp), (guestRip, r.rip), (guestRflags, r.rflags),
     (guestSysenterCs, SyscallMsr.sysenterCs.read r),
     (guestSysenterEsp, r.sysenter.rsp), (guestSysenterEip, r.sysenter.rip),
     (injectedEvent, (g.vmcs.get injectedEvent).setBit 31 false)])
     (pendingDebug, ← loose singleStep traps), (interruptibility, ← loose 0 r.interruptibility)])
     g.savedPlaces, g.savedMode, savedPdptes,
     idleField guestPhysical 64 (pure (g.vmcs.get guestPhysical)),
     idleField guestSmbase 32 (anyOf 0#64 [g.vmcs.get guestSmbase])]
     if g.vmcs.has .saveTimer then g.timeLeft else pure []])
     pure (fieldsOf .tr r.tr.toSystemSegment (Bits.zext 64 (taskRights r.tr))),
     VmxExit.monitorTrap, VmxExit.busLock]
    && !x.byVector VectorOf.debug) then g.pendingTraps sure during.lockedBus
    ((← anyWithin 0xF0FF#64).setBit 16 true))
    (debugReg, 0xF17#64 ||| wide), (io, 0xFFFF007F#64), (apicAccess, bitsBelow 17),
    (eptViolation, bitsBelow 17)].lookup x.code).getD everyBit
    (← eventFields exitingEvent x.event) ++
    [(guestGdtrBase, r.gdtr.base), (guestGdtrLimit, Bits.zext 64 r.gdtr.limit),
    [idleField instructionInfo 32 (pure 0#64),
    [savedLocalTable,
    [VmxExit.init, VmxExit.tprThreshold, VmxExit.virtualizedEoi, VmxExit.apicWrite,
    [← lengthField x during, (guestLinear, linear), (exitReason, reasonWord x.code locked),
    Bits.ofFlags 64
    else pure nested
    let all := hits ||| (← codeHits)
    let word ← originalWord e
    pure ((originalData, ← originalExtra e) :: (← eventFields originalEvent (some word)))
    pure (if ← showsIf .debugTrapsInexact (all != hits) then all else hits)
   (guestLimit k, Bits.zext 64 s.table.limit), (guestRights k, rights)]
  ([(taskSwitch, 0xC000FFFF#64), (controlReg, 0xFFFF0F7F#64 ||| wide),
  (Bits.ofNat 64 code).setBit ExitReason.busLock lockedBus
  [(guestSelector k, Bits.zext 64 s.selector.toBits), (guestBase k, s.table.base),
  disturb (if free then spare else 0#64) (x.qualification.getD 0#64)
  else anyOf 0#64 [g.noted &&& ~~~hits, g.noted]
  else do
  else do unusable .ldtr s.selector (← anyBits 64)
  else do unusable k s.selector (← anyWithin (bitsBelow 32))
  else during.began.number
  else if r.virt.injected.isSome then g.vmcs.get activityState
  else if seg == .fs || seg == .gs then unusable k s.selector s.base
  else pure ((r.virt.injected.map (·.data)).getD (← Fred.eventData e))
  else pure 0#64
  g.vmcs.has .busLockExiting && (during.lockedBus || g.lockExit)
  if !during.event.any (r.notifiedBy ·.1) then during.activity.number
  if !r.cr4.fred || r.notifiedBy e then anyBits 64
  if (← cpu).has .hypervisor then anyWithin (bitsBelow 32) else pure 0#64
  if g.vmcs.pends enabled || g.vmcs.pends singleStep || g.noted == 0#64 then pure g.noted
  if s.present then pure (fieldsOf .ldtr s (Bits.zext 64 (tableRights s)))
  if s.usable then pure (fieldsOf k (system s) (Bits.zext 64 (rights s)))
  if sure || ((← regs).interruptShadow == .movSs
  if x.1 == guestRights .ss then (x.1, x.2.splice 5 cpl) else x
  if x.byVector VectorOf.debug then 0x1680F#64 else
  if ← shows (if doubtful then .debugTrapsInexact else .trapReportFree) then anyBits 4
  let asked := (during.event.filter (·.1.byInstruction)).map (·.2)
  let controls := (g.vmcs.get entryControls).setBit VmxControl.guest64.bit (← regs).efer.lma
  let delayed := r.interruptShadow == .movSs && r.stepsInstructions
  let doubtful := r.breakpointDue == .perhaps || watched
  let due ← showsIf .debugTrapsInexact doubtful
  let early :=
  let exist := (← cpu).vmx.hasField
  let first := g.vmcs.blockedByMovSs && g.vmcs.flags.tf && r.rip == g.vmcs.get guestRip
  let free ← anyFields [msrData, extendedInfo, ioRcx, ioRsi, ioRdi, ioRip]
  let free ← showsIf .vmxReportsFree (spare != 0#64)
  let hidden ← if unloaded then anyBool else showsIf .exitDropsHeldStep (delayed && !sure)
  let hits := (← regs).breakpointDue.hits
  let idle ← Sem.mapM id
  let inner := (← startRegs).delivering.isSome || r.virt.injected.any (·.nestedException)
  let k := Slot.ofSeg seg
  let linear ← (x.linear.map reportedAddress).getD (anyBits 64)
  let lock := r.busLockDue || saved
  let locked ← if x.code == VmxExit.busLock then usualBit true else pure (g.lockedBus during)
  let loose := fun bit => disturb (Bits.ofFlags 64 [(bit, odd)])
  let low := (← regs).addressWidth.wrap la
  let marks ← if nested && e.isDoubleFault then anyOf false [r.virt.injected.isSome]
  let nested := r.cr4.fred && e.kind == .hardwareException && inner
  let odd := r.cr4.fred && r.interruptShadow == .sti && traps.bit singleStep != r.stepsInstructions
  let parts ← Sem.mapM id (Seg.all.map savedSegment ++
  let places := (VmcsRegister.alwaysSaved.flatMap (·.2)).filter (exist ·.1)
  let promised := if unlisted then none else asked
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let s := (← regs).ldtr
  let s := (← regs).segment seg
  let saved ← if trapped then anyOf (r.cpl != ring0) [r.cpl == ring0] else pure false
  let spare := ~~~x.definedBits (← cpu)
  let step := g.stepTrap || (delayed && !hidden)
  let sure := early.contains x.code
  let trapped := !sure && locked && r.debug.debugCtl.bld && (← cpu).has .busLockDetect
  let traps ← g.savedTraps x during
  let unlisted := [VmxExit.eptMisconfigured, VmxExit.instructionTimeout].contains x.code
  let unloaded := delayed && first && !g.vmcs.pends singleStep
  let watched := !sure && !(r.debug.watching .memory ++ r.debug.watching .port).isEmpty
  let wide := c.bitsFor [(12, .apx)]
  match during.next.filter fun _ => during.event.isNone with
  match x.nextRip.or promised with
  pure ((← eventWord e.kind e).marked (← usualBit false) marks)
  pure ((← g.stillNoted) ||| Bits.zext 64 (← pendingHits (doubtful || lock)) |||
  pure (fieldsOf k ⟨s, ⟨base, ← anyBits 32⟩, 0#16⟩
  pure (free ++ idle ++ (← originalFields (during.event.map (·.1))) ++
  pure (if (← cpu).vmx.savesLongMode then [(entryControls, controls)] else [])
  pure (parts.flatten.map (withLevel r.cpl) ++
  return (field, ← if ← shows .idleExitFieldsFree then anyWithin (bitsBelow bits) else usual)
  return if ← showsIf .exitAddressNarrow (low != la) then low else la
  Sem.mapM (fun f => do pure (f, ← anyWithin (bitsBelow (width f)))) fields
  Sem.mapM (fun x => do pure (x.1, ← x.2.read)) (g.vmcs.select VmcsRegister.savedAtExit ++ places)
  x.code == exception && x.event.any (EventWord.vector · == vector)
  | none => anyWithin 15#64
  | none => do pure ((← anyFields [originalData]) ++ (← eventFields originalEvent none))
  | none => idleField instructionLength 32 ((asked.map lengthTo).getD (usualLength during))
  | none => Sem.mapM id [idleField field 31 (pure 0#64), idleField (field + 2) 32 idleCode]
  | some e => do
  | some e => pure [(field, e &&& ~~~high32), (field + 2, e >>> 32)]
  | some next => do return (instructionLength, ← lengthTo next)
  | some next => lengthTo next
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The VMCS fields set on leaving a guest: why it left, and its state. SDM 3C 30.1 to 30.3. -/
/-- A code breakpoint on the next instruction may show too. -/
/-- A field that the exit does not use. -/
/-- A notification of user interrupts does not end HLT. -/
/-- A step that MOV SS delays is `sure` to show only in some exits, and need not show if the entry
/-- After most faults the instruction reports its length. -/
/-- An unused error code is free under a hypervisor. -/
/-- Bits that came without a trap may be dropped. -/
/-- The bits of the qualification that have a meaning. APX widens the number of a register.
/-- The event whose delivery is cut short. SDM 3C 30.2.4 and FRED 11.6.3 differ on the mark of an
/-- The length of the instruction that exits, or that asked for the event being delivered. -/
/-- The privilege level is saved in the rights of SS. -/
/-- Under FRED an exit in the delay after STI may save it and a pending step in any pair, if they
@[expose] public section
breakpoint or `locked` the bus, perhaps at another level. -/
def anyFields (fields : List Nat) : Sem VmcsFields :=
def eventFields (field : Nat) : Option (Bits 64) → Sem VmcsFields
def fieldsOf (k : Slot) (s : SystemSegment) (rights : Bits 64) : VmcsFields :=
def guestState (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
def idleCode : Sem (Bits 64) := do
def idleField (field bits : Nat) (usual : Sem (Bits 64)) : Sem (Nat × Bits 64) := do
def lengthField (x : VmxExit) (during : ExitContext) : Sem (Nat × Bits 64) := do
def lengthTo (next : Bits 64) : Sem (Bits 64) := do return (next - (← regs).rip) &&& 15#64
def lockedBus (during : ExitContext) : Bool :=
def originalExtra (e : Interrupt) : Sem (Bits 64) := do
def originalFields : Option Interrupt → Sem VmcsFields
def originalWord (e : Interrupt) : Sem EventWord := do
def pendingHits (doubtful : Bool) : Sem (Bits 4) := do
def pendingTraps (sure locked : Bool) : Sem (Bits 64) := do
def reasonWord (code : Nat) (lockedBus : Bool) : Bits 64 :=
def report (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
def reportedAddress (la : Bits 64) : Sem (Bits 64) := do
def savedActivity (r : Regs) (during : ExitContext) : Bits 64 :=
def savedLocalTable : Sem VmcsFields := do
def savedMode : Sem VmcsFields := do
def savedPlaces : Sem VmcsFields := do
def savedSegment (seg : Seg) : Sem VmcsFields := do
def savedTraps (x : VmxExit) (during : ExitContext) : Sem (Bits 64) := do
def stillNoted : Sem (Bits 64) :=
def unusable (k : Slot) (s : Selector) (base : Bits 64) : Sem VmcsFields := do
def usualLength (during : ExitContext) : Sem (Bits 64) :=
def VmxExit.byVector (x : VmxExit) (vector : Bits 8) : Bool :=
def VmxExit.definedBits (x : VmxExit) (c : CpuModel) : Bits 64 :=
def VmxExit.savedQualification (x : VmxExit) : Sem (Bits 64) := do
def withLevel (cpl : Bits 2) (x : Nat × Bits 64) : Nat × Bits 64 :=
disagree. -/
end VmxGuest
end X86
injected double fault. -/
loaded the delay with no step pending. The other exits may cut short an instruction that met a
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs PendingDebug
public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.Space
public import X86.Virt.Vmx.Swap
public import X86.Virt.Vmx.Timer
SDM 3C Tables 30-1 to 30-7. -/
variable (g : VmxGuest)
