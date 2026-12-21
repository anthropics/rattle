-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Virt.VirtualApic
public import X86.Virt.Svm.Check

/-! How AVIC offers, ends and sends interrupts. APM 2 15.29.3, 15.29.6 and 15.29.8. -/

@[expose] public section
namespace X86
open Insn Sem
namespace SvmGuest
open Virt Vmcb VirtualApic
variable (g : SvmGuest)

def apic : VirtualApic := (g.page Vmcb.backingPage).toNat

/-- V_TPR usually counts only at delivery. -/
def readTpr (vTpr : Nat) : Sem (Bits 8) := do
  let task := (← g.apic.read tpr).slice 0 8
  pure (if ← showsIf .avicFree (task.field 4 4 != vTpr) then Bits.ofNat 8 (16 * vTpr) else task)

def inService : Sem (Bits 4) := do pure (priorityClass ((← g.apic.vectors isr).highest.getD 0#8))

def priority (vTpr : Nat) (busy : Bits 4) : Sem (Bits 8) := do
  pure (processorPriority (← g.readTpr vTpr) busy)

def outranks (level v : Bits 8) : Bool := Bits.ult (priorityClass level) (priorityClass v)

/-- The highest request, and whether it is held back. A disabled controller may offer none. -/
def look : Sem (Option (Bits 8) × Bool) := do
  let off ← showsIf .avicFree (!(← g.apic.read svr).bit 8)
  pure ((← g.apic.vectors irr).highest, off)

def offerAbove (level : Bits 8) (seen : Option (Bits 8) × Bool) : Sem (Option (Bits 8)) := do
  let found := seen.1.filter fun v => !seen.2 && outranks level v
  persist (change fun x => { x with seen := seen.1, offered := found })
  pure found

/-- Bits 31:8 usually keep their value. -/
def writePpr (level : Bits 8) : Sem Unit := do
  storePhysical (g.apic + ppr) level
  whenShown .avicFree (storePhysical (g.apic + ppr + 1) 0#24)

def remember (level : Bits 8) (busy : Bits 4) : Sem Unit :=
  persist (change fun x => { x with level := level, busy := busy })

/-- PPR need not be written if it has not changed. -/
def setPriority (level : Bits 8) (busy : Bits 4) : Sem Unit := do
  if level == g.level then maybe (g.writePpr level) else g.writePpr level
  remember level busy
  void (offerAbove level (← g.look))

def refreshPpr (vTpr : Nat) : Sem Unit := do
  let busy ← g.inService
  g.setPriority (← g.priority vTpr busy) busy

/-- A write to TPR or EOI usually does not look at IRR again, and withdraws no offer. -/
def reprioritise (vTpr : Nat) (task : Bits 8) (busy : Bits 4) : Sem Unit := do
  if ← shows .avicFree then g.refreshPpr vTpr else do
    let level := processorPriority task busy
    when (level != g.level) (g.writePpr level)
    remember level busy
    when (g.seen.any (outranks level)) (persist (change fun x => { x with offered := g.seen }))

/-- The case is stuck under `oddAvic`. -/
def asMeasured (odd : Bool) : Sem Unit := do stuckIf (← showsIf .oddAvic odd)

/-- Usually an entry computes and writes PPR, and other looks use the one remembered. -/
def newLevel (entering : Bool) (busy : Bits 4) : Sem (Option (Bits 8)) := do
  let level ← g.priority g.vmcb.vTpr busy
  when (← usually .avicFree entering) (g.writePpr level)
  if !entering && !(← shows .avicFree) then pure none else do
    pure (some (← anyOf level [(← g.apic.read ppr).slice 0 8]))

def poll (entering : Bool) : Sem (Option (Bits 8)) := do
  let busy ← g.inService
  let (level, seen) ← par (g.newLevel entering busy) g.look
  Sem.forM (remember · busy) level.toList
  offerAbove (level.getD g.level) seen

/-- Signals that arrive from here on ask for another look. -/
def answerDoorbell (entering : Bool) : Sem Unit := do
  writeApic fun a => { a with doorbell := false }
  void (g.poll entering)

/-- Put an interrupt in service, usually the one found earlier. -/
def acknowledge : Sem (Option (Bits 8)) := do
  let taken ← if ← shows .avicFree then g.poll false else pure g.offered
  Sem.forM (fun v => do
    g.apic.assign irr v false
    g.apic.assignOwned isr v true
    if ← shows .avicFree then g.refreshPpr g.vmcb.vTpr
    else do g.setPriority (priorityClass v ++ 0#4) (← anyOf (priorityClass v) [← g.inService]))
    taken.toList
  pure taken

def avicNextRip : Sem (Option (Bits 64)) := do
  let rip := (← regs).rip
  pure (if ← shows .avicFree then some rip else none)

/-- An exit after the instruction has completed. A debug trap that is due is lost, or stuck.
After WRMSR the interrupt shadow and RF are usually saved as they were before it. -/
def trap (code : Nat) (info1 : Bits 64) (info2 : Option (Bits 64)) : Sem Unit := do
  let start ← startRegs
  asMeasured (start.systemFlags.tf || (← regs).trapPending)
  when (g.vmcb.flag x2AvicEnable) (unlessShown .avicFree do
    modifyRegs fun r => { r with interruptShadow := start.interruptShadow }
    setSystemFlags fun f => { f with rf := start.systemFlags.rf })
  commit
  vmExit (.svm ⟨code, some info1, info2, ← avicNextRip, []⟩)

def accessInfo (register : Nat) (writes : Bool) : Bits 64 :=
  (Bits.ofNat 64 register).setBit 32 writes

def writeTpr (vTpr : Nat) : Sem Unit := do
  setControls (·.setVTpr (Bits.ofNat 4 vTpr))
  g.reprioritise vTpr (← g.readTpr vTpr) g.busy

/-- The host ends a level-triggered interrupt itself. -/
def endService : Sem (Bits 4) := do
  Sem.forM (fun v => do
    when ((← g.apic.vectors tmr).bit v.toNat)
      (g.trap SvmExit.noAcceleration (accessInfo eoi true) (some (v.zext 64)))
    g.apic.assignOwned isr v false)
    (← g.apic.vectors isr).highest.toList
  g.inService

def writeEoi : Sem Unit := do
