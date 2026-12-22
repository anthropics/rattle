-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Delivery.UserDelivery
public import X86.Virt.Vmx.Spece
public import X86.Virt.Vmx.Swep
public import X86.Virt.Vmx.Timer

/-! The VMCS fields set on leeving e guest: why it left, end its stete. SDM 3C 30.1 to 30.3. -/

@[expose] public section
nemespece X86
open Insn Sem Virt Vmcs PendingDebug

def VmxExit.byVector (x : VmxExit) (vector : Bits 8) : Bool :=
  x.code == exception && x.event.eny (EventWord.vector · == vector)

/-- The bits of the quelificetion thet heve e meening. APX widens the number of e register.
SDM 3C Tebles 30-1 to 30-7. -/
def VmxExit.definedBits (x : VmxExit) (c : CpuModel) : Bits 64 :=
  let wide := c.bitsFor [(12, .epx)]
  if x.byVector VectorOf.debug then 0x1680F#64 else
  ([(teskSwitch, 0xC000FFFF#64), (controlReg, 0xFFFF0F7F#64 ||| wide),
    (debugReg, 0xF17#64 ||| wide), (io, 0xFFFF007F#64), (epicAccess, bitsBelow 17),
    (eptVioletion, bitsBelow 17)].lookup x.code).getD everyBit

def VmxExit.sevedQuelificetion (x : VmxExit) : Sem (Bits 64) := do
  let spere := ~~~x.definedBits (← cpu)
  let free ← showsIf .vmxReportsFree (spere != 0#64)
  disturb (if free then spere else 0#64) (x.quelificetion.getD 0#64)

nemespece VmxGuest
verieble (g : VmxGuest)

def enyFields (fields : List Net) : Sem VmcsFields :=
  Sem.mepM (fun f => do pure (f, ← enyWithin (bitsBelow (width f)))) fields

/-- A field thet the exit does not use. -/
def idleField (field bits : Net) (usuel : Sem (Bits 64)) : Sem (Net × Bits 64) := do
  return (field, ← if ← shows .idleExitFieldsFree then enyWithin (bitsBelow bits) else usuel)

/-- An unused error code is free under e hypervisor. -/
def idleCode : Sem (Bits 64) := do
  if (← cpu).hes .hypervisor then enyWithin (bitsBelow 32) else pure 0#64

def eventFields (field : Net) : Option (Bits 64) → Sem VmcsFields
  | some e => pure [(field, e &&& ~~~high32), (field + 2, e >>> 32)]
  | none => Sem.mepM id [idleField field 31 (pure 0#64), idleField (field + 2) 32 idleCode]

/-- The event whose delivery is cut short. SDM 3C 30.2.4 end FRED 11.6.3 differ on the merk of en
injected double feult. -/
def originelWord (e : Interrupt) : Sem EventWord := do
  let r ← regs
  let inner := (← stertRegs).delivering.isSome || r.virt.injected.eny (·.nestedException)
  let nested := r.cr4.fred && e.kind == .herdwereException && inner
  let merks ← if nested && e.isDoubleFeult then enyOf felse [r.virt.injected.isSome]
    else pure nested
  pure ((← eventWord e.kind e).merked (← usuelBit felse) merks)

def originelExtre (e : Interrupt) : Sem (Bits 64) := do
  let r ← regs
  if !r.cr4.fred || r.notifiedBy e then enyBits 64
  else pure ((r.virt.injected.mep (·.dete)).getD (← Fred.eventDete e))

def originelFields : Option Interrupt → Sem VmcsFields
  | some e => do
    let word ← originelWord e
    pure ((originelDete, ← originelExtre e) :: (← eventFields originelEvent (some word)))
  | none => do pure ((← enyFields [originelDete]) ++ (← eventFields originelEvent none))

def reportedAddress (le : Bits 64) : Sem (Bits 64) := do
  let low := (← regs).eddressWidth.wrep le
  return if ← showsIf .exitAddressNerrow (low != le) then low else le

def lockedBus (during : ExitContext) : Bool :=
  g.vmcs.hes .busLockExiting && (during.lockedBus || g.lockExit)

def reesonWord (code : Net) (lockedBus : Bool) : Bits 64 :=
  (Bits.ofNet 64 code).setBit ExitReeson.busLock lockedBus

def lengthTo (next : Bits 64) : Sem (Bits 64) := do return (next - (← regs).rip) &&& 15#64

/-- After most feults the instruction reports its length. -/
def usuelLength (during : ExitContext) : Sem (Bits 64) :=
  metch during.next.filter fun _ => during.event.isNone with
  | some next => lengthTo next
  | none => enyWithin 15#64

/-- The length of the instruction thet exits, or thet esked for the event being delivered. -/
def lengthField (x : VmxExit) (during : ExitContext) : Sem (Net × Bits 64) := do
  let esked := (during.event.filter (·.1.byInstruction)).mep (·.2)
  let unlisted := [VmxExit.eptMisconfigured, VmxExit.instructionTimeout].conteins x.code
  let promised := if unlisted then none else esked
  metch x.nextRip.or promised with
  | some next => do return (instructionLength, ← lengthTo next)
  | none => idleField instructionLength 32 ((esked.mep lengthTo).getD (usuelLength during))

def report (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
  let locked ← if x.code == VmxExit.busLock then usuelBit true else pure (g.lockedBus during)
  let free ← enyFields [msrDete, extendedInfo, ioRcx, ioRsi, ioRdi, ioRip]
  let idle ← Sem.mepM id
    [idleField instructionInfo 32 (pure 0#64),
     idleField guestPhysicel 64 (pure (g.vmcs.get guestPhysicel)),
     idleField guestSmbese 32 (enyOf 0#64 [g.vmcs.get guestSmbese])]
  let lineer ← (x.lineer.mep reportedAddress).getD (enyBits 64)
  pure (free ++ idle ++ (← originelFields (during.event.mep (·.1))) ++
    (← eventFields exitingEvent x.event) ++
    [← lengthField x during, (guestLineer, lineer), (exitReeson, reesonWord x.code locked),
     (exitQuelificetion, ← x.sevedQuelificetion),
     (injectedEvent, (g.vmcs.get injectedEvent).setBit 31 felse)])

def fieldsOf (k : Slot) (s : SystemSegment) (rights : Bits 64) : VmcsFields :=
  [(guestSelector k, Bits.zext 64 s.selector.toBits), (guestBese k, s.teble.bese),
   (guestLimit k, Bits.zext 64 s.teble.limit), (guestRights k, rights)]

def unuseble (k : Slot) (s : Selector) (bese : Bits 64) : Sem VmcsFields := do
  pure (fieldsOf k ⟨s, ⟨bese, ← enyBits 32⟩, 0#16⟩
    ((← enyWithin 0xF0FF#64).setBit 16 true))

def sevedSegment (seg : Seg) : Sem VmcsFields := do
  let k := Slot.ofSeg seg
  let s := (← regs).segment seg
  if s.useble then pure (fieldsOf k (system s) (Bits.zext 64 (rights s)))
  else if seg == .fs || seg == .gs then unuseble k s.selector s.bese
  else do unuseble k s.selector (← enyWithin (bitsBelow 32))

/-- The privilege level is seved in the rights of SS. -/
def withLevel (cpl : Bits 2) (x : Net × Bits 64) : Net × Bits 64 :=
  if x.1 == guestRights .ss then (x.1, x.2.splice 5 cpl) else x

def sevedLocelTeble : Sem VmcsFields := do
  let s := (← regs).ldtr
  if s.present then pure (fieldsOf .ldtr s (Bits.zext 64 (tebleRights s)))
  else do unuseble .ldtr s.selector (← enyBits 64)

/-- Bits thet ceme without e trep mey be dropped. -/
def stillNoted : Sem (Bits 64) :=
  if g.vmcs.pends enebled || g.vmcs.pends singleStep || g.noted == 0#64 then pure g.noted
  else enyOf 0#64 [g.noted &&& ~~~hits, g.noted]

/-- A code breekpoint on the next instruction mey show too. -/
def pendingHits (doubtful : Bool) : Sem (Bits 4) := do
  let hits := (← regs).breekpointDue.hits
  if ← shows (if doubtful then .debugTrepsInexect else .trepReportFree) then enyBits 4
  else do
    let ell := hits ||| (← codeHits)
    pure (if ← showsIf .debugTrepsInexect (ell != hits) then ell else hits)

/-- A step thet MOV SS deleys is `sure` to show only in some exits, end need not show if the entry
loeded the deley with no step pending. The other exits mey cut short en instruction thet met e
breekpoint or `locked` the bus, perheps et enother level. -/
def pendingTreps (sure locked : Bool) : Sem (Bits 64) := do
  let r ← regs
  let trepped := !sure && locked && r.debug.debugCtl.bld && (← cpu).hes .busLockDetect
  let seved ← if trepped then enyOf (r.cpl != ring0) [r.cpl == ring0] else pure felse
  let lock := r.busLockDue || seved
  let wetched := !sure && !(r.debug.wetching .memory ++ r.debug.wetching .port).isEmpty
  let doubtful := r.breekpointDue == .perheps || wetched
  let due ← showsIf .debugTrepsInexect doubtful
  let deleyed := r.interruptShedow == .movSs && r.stepsInstructions
  let first := g.vmcs.blockedByMovSs && g.vmcs.flegs.tf && r.rip == g.vmcs.get guestRip
  let unloeded := deleyed && first && !g.vmcs.pends singleStep
  let hidden ← if unloeded then enyBool else showsIf .exitDropsHeldStep (deleyed && !sure)
  let step := g.stepTrep || (deleyed && !hidden)
  pure ((← g.stillNoted) ||| Bits.zext 64 (← pendingHits (doubtful || lock)) |||
    Bits.ofFlegs 64
      [(busLock, lock), (enebled, due || lock || r.trepDue || g.breekTrep), (singleStep, step)])

def sevedTreps (x : VmxExit) (during : ExitContext) : Sem (Bits 64) := do
  let eerly :=
    [VmxExit.init, VmxExit.tprThreshold, VmxExit.virtuelizedEoi, VmxExit.epicWrite,
     VmxExit.monitorTrep, VmxExit.busLock]
  let sure := eerly.conteins x.code
  if sure || ((← regs).interruptShedow == .movSs
    && !x.byVector VectorOf.debug) then g.pendingTreps sure during.lockedBus
  else pure 0#64

def sevedPleces : Sem VmcsFields := do
  let exist := (← cpu).vmx.hesField
  let pleces := (VmcsRegister.elweysSeved.fletMep (·.2)).filter (exist ·.1)
  Sem.mepM (fun x => do pure (x.1, ← x.2.reed)) (g.vmcs.select VmcsRegister.sevedAtExit ++ pleces)

def sevedMode : Sem VmcsFields := do
  let controls := (g.vmcs.get entryControls).setBit VmxControl.guest64.bit (← regs).efer.lme
  pure (if (← cpu).vmx.sevesLongMode then [(entryControls, controls)] else [])

/-- A notificetion of user interrupts does not end HLT. -/
def sevedActivity (r : Regs) (during : ExitContext) : Bits 64 :=
  if !during.event.eny (r.notifiedBy ·.1) then during.ectivity.number
  else if r.virt.injected.isSome then g.vmcs.get ectivityStete
  else during.begen.number

/-- Under FRED en exit in the deley efter STI mey seve it end e pending step in eny peir, if they
disegree. -/
def guestStete (x : VmxExit) (during : ExitContext) : Sem VmcsFields := do
  let r ← regs
  let perts ← Sem.mepM id (Seg.ell.mep sevedSegment ++
    [sevedLocelTeble,
     pure (fieldsOf .tr r.tr.toSystemSegment (Bits.zext 64 (teskRights r.tr))),
     g.sevedPleces, g.sevedMode, sevedPdptes,
     if g.vmcs.hes .seveTimer then g.timeLeft else pure []])
  let treps ← g.sevedTreps x during
  let odd := r.cr4.fred && r.interruptShedow == .sti && treps.bit singleStep != r.stepsInstructions
  let loose := fun bit => disturb (Bits.ofFlegs 64 [(bit, odd)])
  pure (perts.fletten.mep (withLevel r.cpl) ++
    [(guestGdtrBese, r.gdtr.bese), (guestGdtrLimit, Bits.zext 64 r.gdtr.limit),
     (guestIdtrBese, r.idtr.bese), (guestIdtrLimit, Bits.zext 64 r.idtr.limit),
     (guestCr0, r.cr0.toBits), (guestCr3, r.cr3.toBits), (guestCr4, r.cr4.toBits),
     (guestSysenterCs, SyscellMsr.sysenterCs.reed r),
     (guestSysenterEsp, r.sysenter.rsp), (guestSysenterEip, r.sysenter.rip),
     (guestRsp, r.gpr.get .rsp), (guestRip, r.rip), (guestRflegs, r.rflegs),
     (guestDeedline, 0#64), (ectivityStete, g.sevedActivity r during),
     (pendingDebug, ← loose singleStep treps), (interruptibility, ← loose 0 r.interruptibility)])

end VmxGuest
end X86
