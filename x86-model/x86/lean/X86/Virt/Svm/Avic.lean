









































      (g.trap SvmExit.noAcceleration (accessInfo eoi true) (some (v.zext 64)))
    (some (why.id ++ shown))
    (← g.apic.vectors isr).highest.toList
    asMeasured (!flat && x.field 4 4 == 15)
    asMeasured (format != 15 && format != 0)
    else do g.setPriority (priorityClass v ++ 0#4) (← anyOf (priorityClass v) [← g.inService]))
    else void (g.poll false)
    g.apic.assign irr v false
    g.apic.assignOwned isr v false)
    g.apic.assignOwned isr v true
    g.request g.apic (Icr.vector command)
    Icr.post .doorbell (.one (Bits.zext 32 (host.slice 0 12)))
    if ← shows .avicFree then do Icr.post .doorbell (.one (← cpu).apicId)
    if ← shows .avicFree then g.refreshPpr g.vmcb.vTpr
    let all ← lift (Prog.shuffle .avicFree (← g.targets command))
    let asleep := (← parAll (all.map (g.sendTo command))).flatten
    let first := 16 * x.field 16 16
    let flat := format % 2 == 1
    let format := (← g.apic.read dfr).field 28 4
    let host ← anyOf entry (first.filter (· != entry)).toList
    let level := processorPriority task busy
    let quarterCluster := first / 64
    let whole ← showsIf .ipiIndexCountsCluster (first != 0)
    modifyRegs fun r => { r with interruptShadow := start.interruptShadow }
    pure ((members 16).map fun k => named (k + if whole then first else quarterCluster) (first + k))
    pure (some (← anyOf level [(← g.apic.read ppr).slice 0 8]))
    pure (some entry)
    pure []
    remember level busy
    Sem.forM (g.incomplete command .notRunning) (asleep.take 1)
    Sem.mapM g.logicalTarget (if flat then members 8 else (members 4).map (4 * x.field 4 4 + ·))
    setSystemFlags fun f => { f with rf := start.systemFlags.rf })
    stuckUnless (entry.field 52 10 == 0)
    taken.toList
    target.assign irr vector true
    unlessShown .avicFree (Sem.forM (fun x => void (g.targetEntry command x)) all)
    when (!isValid entry) (g.incomplete command .target x.index)
    when ((← g.apic.vectors tmr).bit v.toNat)
    when (2 ^ (← cpu).physBits ≤ᵇ entryPage entry) (g.incomplete command .backingPage x.index)
    when (g.seen.any (outranks level)) (persist (change fun x => { x with offered := g.seen }))
    when (level != g.level) (g.writePpr level)
    whenShown .avicFree (target.assign tmr vector false)
  (Bits.ofNat 64 register).setBit 32 writes
  asMeasured (!Bits.subsetOf command ApicMsr.icrBits)
  asMeasured (!sender && entryPage (entries.getD own 0#64) != g.apic)
  asMeasured (entry.field 8 23 != 0)
  asMeasured (start.systemFlags.tf || (← regs).trapPending)
  commit
  else do
  else do
  else if !g.vmcb.xAvic then do
  else if !isRunning entry then pure [x.index] else do
  g.inService
  g.reprioritise g.vmcb.vTpr task busy
  g.reprioritise vTpr (← g.readTpr vTpr) g.busy
  g.setPriority (← g.priority vTpr busy) busy
  g.trap SvmExit.incompleteIpi (command.setBit 12 (busy || command.bit 12))
  id : Option Nat
  if !counts then pure []
  if !entering && !(← shows .avicFree) then pure none else do
  if !Icr.logical command then pure [named x.toNat x.toNat]
  if Icr.shorthand command == .self then do
  if level == g.level then maybe (g.writePpr level) else g.writePpr level
  if x.optional && !isValid entry then pure none else do
  if ← shows .avicFree then g.refreshPpr vTpr else do
  index : Nat
  let (busy, task) ← par g.endService (g.readTpr g.vmcb.vTpr)
  let (level, seen) ← par (g.newLevel entering busy) g.look
  let all := (List.range (g.vmcb.lastApic + 1)).map fun k => IpiTarget.mk k (some k) true
  let all := if g.vmcb.xAvic then command.field 56 8 == 255 else ~~~command >>> 32 == 0#64
  let busy ← g.inService
  let busy ← g.inService
  let busy ← shows .avicFree
  let counts ← if isValid entry == first.isSome then pure first.isSome else anyBool
  let entries ← Sem.mapM g.physicalEntry all
  let entry ← g.physicalEntry x
  let entry ← g.physicalEntry x
  let entry ← loadPhysical 32 ((g.page logicalTable).toNat + 4 * index)
  let first ← g.targetEntry command x
  let fixed := !Icr.logical command && why.hasIndex && index <ᵇ pageBytes
  let found := seen.1.filter fun v => !seen.2 && outranks level v
  let illegal := !legalVector (Icr.vector command)
  let level ← g.priority g.vmcb.vTpr busy
  let limit := g.vmcb.apicLimit (← cpu)
  let members := fun width => (List.range width).filter x.bit
  let named := fun k id => IpiTarget.mk (if id ≤ᵇ limit then k else 2 ^ 32 - 1) (some id) false
  let odd := DeliveryMode.of command != .fixed || Icr.levelTriggered command
  let off ← showsIf .avicFree (!(← g.apic.read svr).bit 8)
  let own := (← g.apic.read apicId).toNat / if g.vmcb.xAvic then 2 ^ 24 else 1
  let rip := (← regs).rip
  let shown ← if ← showsIf .avicFree (!fixed) then anyBits 32 else pure (Bits.ofNat 32 index)
  let start ← startRegs
  let taken ← if ← shows .avicFree then g.poll false else pure g.offered
  let task := (← g.apic.read tpr).slice 0 8
  let x : Bits 64 := if g.vmcb.xAvic then command >>> 56 else command >>> 32
  match Icr.shorthand command with
  match x.id.filter (· ≤ᵇ g.vmcb.lastApic) with
  offerAbove (level.getD g.level) seen
  optional : Bool
  persist (change fun x => { x with level := level, busy := busy })
  persist (change fun x => { x with seen := seen.1, offered := found })
  pure ((← g.apic.vectors irr).highest, off)
  pure (all.filter fun x => sender || x.index != own)
  pure (if ← shows .avicFree then some rip else none)
  pure (if ← showsIf .avicFree (task.field 4 4 != vTpr) then Bits.ofNat 8 (16 * vTpr) else task)
  pure (processorPriority (← g.readTpr vTpr) busy)
  pure found
  pure taken
  pure ⟨index, if entry.msb && entry.field 8 4 == 0 then some (entry.field 0 8) else none, false⟩
  remember level busy
  Sem.forM (fun v => do
  Sem.forM (fun v => do
  Sem.forM (fun y => g.request (entryPage y) (Icr.vector command)) first.toList
  Sem.forM (remember · busy) level.toList
  setControls (·.setVTpr (Bits.ofNat 4 vTpr))
  storePhysical (g.apic + ppr) level
  stuckIf (g.vmcb.xAvic && isValid (entries.getD 255 0#64))
  unlessShownIf .avicFree (!(← target.read svr).bit 8) do
  vmExit (.svm ⟨code, some info1, info2, ← avicNextRip, []⟩)
  void (g.poll entering)
  void (offerAbove level (← g.look))
  when (g.vmcb.flag x2AvicEnable) (unlessShown .avicFree do
  when (odd && !(← showsIf .avicFree (odd && illegal))) (g.incomplete command .type 0)
  when (← usually .avicFree entering) (g.writePpr level)
  when busy (g.apic.write icrLow ((command.slice 0 32).setBit 12 true))
  when g.vmcb.xAvic (fence .drain)
  when illegal (g.incomplete command .vector 0)
  whenShown .avicFree (storePhysical (g.apic + ppr + 1) 0#24)
  writeApic fun a => { a with doorbell := false }
  | .allExcludingSelf => g.everyone false
  | .backingPage => 3#32
  | .none => if all then g.everyone true else g.directed command
  | .notRunning => 1#32
  | .target => 2#32
  | .type => 0#32
  | .type | .vector => false
  | .vector => 4#32
  | _ => g.everyone true
  | _ => true
  | none => pure 0#64
  | some id => loadPhysical 64 ((g.page physicalTable).toNat + 8 * id)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! How AVIC offers, ends and sends interrupts. APM 2 15.29.3, 15.29.6 and 15.29.8. -/
/-- A destination: the index that an exit reports, its number in the physical table, and whether
/-- A disabled controller may refuse. The vector is usually not marked edge-triggered. With
/-- A reserved format is usually flat if odd and clustered if even. Cluster 15 is reserved. -/
/-- A write to TPR or EOI usually does not look at IRR again, and withdraws no offer. -/
/-- An exit after the instruction has completed. A debug trap that is due is lost, or stuck.
/-- APM 2 15.29.5.2. -/
/-- Bits 31:8 usually keep their value. -/
/-- PPR need not be written if it has not changed. -/
/-- Put an interrupt in service, usually the one found earlier. -/
/-- Returns the target if it is not running. APM 2 15.29.6.1. -/
/-- Signals that arrive from here on ask for another look. -/
/-- The case is stuck under `oddAvic`. -/
/-- The command may be left marked busy. The manual fixes only an index into the physical table. -/
/-- The highest request, and whether it is held back. A disabled controller may offer none. -/
/-- The host ends a level-triggered interrupt itself. -/
/-- The sender is known by its ID register. xAVIC reserves entry FFH. -/
/-- Usually an entry computes and writes PPR, and other looks use the one remembered. -/
/-- Usually the steps of APM 2 15.29.6.1 come in order. Those for different targets may
/-- V_TPR usually counts only at delivery. -/
@[expose] public section
After WRMSR the interrupt shadow and RF are usually saved as they were before it. -/
def accessInfo (register : Nat) (writes : Bool) : Bits 64 :=
def acknowledge : Sem (Option (Bits 8)) := do
def answerDoorbell (entering : Bool) : Sem Unit := do
def apic : VirtualApic := (g.page Vmcb.backingPage).toNat
def asMeasured (odd : Bool) : Sem Unit := do stuckIf (← showsIf .oddAvic odd)
def avicNextRip : Sem (Option (Bits 64)) := do
def directed (command : Bits 64) : Sem (List IpiTarget) := do
def endService : Sem (Bits 4) := do
def entryPage (entry : Bits 64) : VirtualApic := entry.field 12 40 * pageBytes
def everyone (sender : Bool) : Sem (List IpiTarget) := do
def incomplete (command : Bits 64) (why : IpiFailure) (index : Nat) : Sem Unit := do
def inService : Sem (Bits 4) := do pure (priorityClass ((← g.apic.vectors isr).highest.getD 0#8))
def IpiFailure.hasIndex : IpiFailure → Bool
def IpiFailure.id : IpiFailure → Bits 32
def isRunning (entry : Bits 64) : Bool := entry.bit 62
def isValid (entry : Bits 64) : Bool := entry.bit 63
def logicalTarget (index : Nat) : Sem IpiTarget := do
def look : Sem (Option (Bits 8) × Bool) := do
def newLevel (entering : Bool) (busy : Bits 4) : Sem (Option (Bits 8)) := do
def offerAbove (level : Bits 8) (seen : Option (Bits 8) × Bool) : Sem (Option (Bits 8)) := do
def outranks (level v : Bits 8) : Bool := Bits.ult (priorityClass level) (priorityClass v)
def physicalEntry (x : IpiTarget) : Sem (Bits 64) :=
def poll (entering : Bool) : Sem (Option (Bits 8)) := do
def priority (vTpr : Nat) (busy : Bits 4) : Sem (Bits 8) := do
def readTpr (vTpr : Nat) : Sem (Bits 8) := do
def refreshPpr (vTpr : Nat) : Sem Unit := do
def remember (level : Bits 8) (busy : Bits 4) : Sem Unit :=
def reprioritise (vTpr : Nat) (task : Bits 8) (busy : Bits 4) : Sem Unit := do
def request (target : VirtualApic) (vector : Bits 8) : Sem Unit := do
def send (command : Bits 64) : Sem Unit := do
def sendTo (command : Bits 64) (x : IpiTarget) : Sem (List Nat) := do
def setPriority (level : Bits 8) (busy : Bits 4) : Sem Unit := do
def targetEntry (command : Bits 64) (x : IpiTarget) : Sem (Option (Bits 64)) := do
def targets (command : Bits 64) : Sem (List IpiTarget) :=
def trap (code : Nat) (info1 : Bits 64) (info2 : Option (Bits 64)) : Sem Unit := do
def writeEoi : Sem Unit := do
def writePpr (level : Bits 8) : Sem Unit := do
def writeTpr (vTpr : Nat) : Sem Unit := do
end SvmGuest
end X86
inductive IpiFailure | type | notRunning | target | backingPage | vector
interleave. -/
it is skipped if invalid. -/
module
namespace SvmGuest
namespace X86
open Insn Sem
open Virt Vmcb VirtualApic
public import X86.Msr.ApicMsr
public import X86.Virt.Svm.Check
public import X86.Virt.VirtualApic
structure IpiTarget where
variable (g : SvmGuest)
xAVIC the request comes after older stores. -/
